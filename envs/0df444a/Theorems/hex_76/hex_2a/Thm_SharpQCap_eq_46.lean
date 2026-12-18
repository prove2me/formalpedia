-- Prove2me | Theorems.hex_76.hex_2a.Thm_SharpQCap_eq_46
-- name    : SharpQCap.eq_46
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:14:42.558885+00:00
-- url     : https://prove2.me/theorems/762abd02-001f-556c-ab36-919bb659acc3
-- title:
--   Eq. (46) — full Choi rank gives $w_{AD}(\mathcal N)>0$ (corrected: $U_{AD}(\mathcal N)<\log\min\{|A'|,|B|\}$ needs $\min\{|A'|,|B|\}\ge2$)
-- statement:
--   Let $\mathcal N:A'\to B$ be a channel with positive definite Choi operator $J_{\mathcal N}>0$. Then:
--
--   1. for every full-rank state $\tau_B$, the replacer channel $\mathcal A_\tau(\rho)=\mathrm{Tr}(\rho)\tau_B$ exists, and every channel acting as $\mathcal A_\tau$ is antidegradable with Choi operator $I_A\otimes\tau_B$;
--   2. for every full-rank state $\tau_B$ and every $0<w\le\min\{1,\lambda_{\min}[(I_A\otimes\tau_B^{-1/2})J_{\mathcal N}(I_A\otimes\tau_B^{-1/2})]\}$, $w$ is feasible in (41) (it lies in the feasible set of $w_{AD}(\mathcal N)$) and $J_{\mathcal N}-w(I_A\otimes\tau_B)\ge0$;
--   3. $w_{AD}(\mathcal N)>0$;
--   4. if $\min\{|A'|,|B|\}\ge2$, then $U_{AD}(\mathcal N)<\log_2\min\{|A'|,|B|\}$.
--
--   Differences from the source:
--   - correction: U_AD(N) < log min{|A′|, |B|} strictly, for every full-Choi-rank channel → the strict inequality under the added hypothesis min{|A′|, |B|} ≥ 2 (clauses 1–3 unconditional); reason: when min{|A′|, |B|} = 1, log min = 0 and U_AD(N) = (1 − w_AD) · 0 = 0, so the strict inequality fails; counterexample |B| = 1, N the trace map, J_N = I_A > 0. The paper's derivation (w_AD > 0 ⇒ (1 − w_AD) log m < log m) needs log m > 0. Excluded cases: |A′| = 1 or |B| = 1
--   - reading: the replacer channel A_τ is antidegradable and has Choi operator I_A ⊗ τ_B → existence of a channel acting as Tr(ρ)τ, and the two properties for every channel acting so; τ a full-rank state (trace 1); reason: A_τ is a channel only for Tr τ = 1; antidegradability does not depend on the Kraus representation
--   - encoding: λ_min and τ_B^{−1/2} → λ_min(H) = sup{μ | H − μI ≥ 0}; τ^{−1/2} from the spectral decomposition of τ; reason: the smallest eigenvalue and the inverse square root of a positive definite matrix; same values
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Eq. (46) (full Choi rank gives positive weight), p. 8

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_91.hex_87.Def_SharpQCap_AntidegradableWeight

/-!
Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Eq. (46), p. 8:
"Every channel with `J_N > 0` has `w_AD(N) > 0`. Indeed, the replacer channel
`A_τ(ρ) = Tr(ρ)τ_B` with full-rank `τ_B` is antidegradable and has Choi operator `I_A ⊗ τ_B`. An
explicit feasible choice is any `0 < w ≤ min{1, λ_min[(I_A ⊗ τ_B^{−1/2}) J_N (I_A ⊗ τ_B^{−1/2})]}`
(46), for which `J_N − w(I_A ⊗ τ_B) ≥ 0`. Hence `U_AD(N) < log min{|A′|, |B|}` strictly, for every
full-Choi-rank channel."

Correction: the last sentence fails when `min{|A′|, |B|} = 1` (then `log min = 0 = U_AD(N)`; e.g.
`|B| = 1`, the trace map, `J_N = I_A > 0`); clause (iv) assumes `min{|A′|, |B|} ≥ 2`.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace SharpQCap

open WildeQIT

/-- **Eq. (46)** (full Choi rank gives positive antidegradable weight; corrected:
`min{|A′|, |B|} ≥ 2` in the strict inequality for `U_AD`). -/
theorem eq_46 {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
    (N : QChannel A' B) (hJ : (choi N).PosDef) :
    (∀ τ : Matrix B B ℂ, τ.PosDef → τ.trace = 1 →
      (∃ A : QChannel A' B, ∀ X : Matrix A' A' ℂ, A.apply X = X.trace • τ) ∧
      ∀ A : QChannel A' B, (∀ X : Matrix A' A' ℂ, A.apply X = X.trace • τ) →
        IsAntidegradable A ∧ choi A = (1 : Matrix A' A' ℂ) ⊗ₖ τ) ∧
    (∀ (τ : Matrix B B ℂ) (hτ : τ.PosDef), τ.trace = 1 → ∀ w : ℝ, 0 < w → w ≤ 1 →
      w ≤ lambdaMin (((1 : Matrix A' A' ℂ) ⊗ₖ hermRpow hτ.1 (-(1 / 2))) * choi N *
        ((1 : Matrix A' A' ℂ) ⊗ₖ hermRpow hτ.1 (-(1 / 2)))) →
      w ∈ adWeightSet N ∧ (choi N - (w : ℂ) • ((1 : Matrix A' A' ℂ) ⊗ₖ τ)).PosSemidef) ∧
    0 < wAD N ∧
    (2 ≤ min (Fintype.card A') (Fintype.card B) →
      UAD N < Real.logb 2 (min (Fintype.card A' : ℝ) (Fintype.card B))) := by sorry

end SharpQCap
