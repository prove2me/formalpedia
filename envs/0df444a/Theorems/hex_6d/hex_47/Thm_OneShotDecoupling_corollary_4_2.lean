-- Prove2me | Theorems.hex_6d.hex_47.Thm_OneShotDecoupling_corollary_4_2
-- name    : OneShotDecoupling.corollary_4_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:27.577823+00:00
-- url     : https://prove2.me/theorems/6d47cf12-8541-5d15-8b77-08ea343b9ef6
-- title:
--   Corollary 4.2 — decoupling converse for a Haar-randomized $\mathcal T$, with $\tau_{AB}=J(\mathcal T)$
-- statement:
--   Let $\rho_{AE}\in\mathcal S_=(\mathcal H_{AE})$ and $\mathcal T_{A\to B}$ a TPCPM with $\int_{\mathbb U(A)}\|\mathcal T_{A\to B}(U_A\rho_{AE}U_A^\dagger)-\mathcal T_{A\to B}(U_A\rho_AU_A^\dagger)\otimes\rho_E\|_1\,dU\le\varepsilon$ (58), i.e. the premise of Theorem 4.1 for $\bar{\mathcal T}=\mathcal T\circ\mathcal U_A$ with a Haar-random unitary channel $\mathcal U_A$. Then for any $\varepsilon',\varepsilon''>0$,
--   $$H^{2\sqrt{6\varepsilon''+2\varepsilon}+2\sqrt{\varepsilon'}+\varepsilon''}_{\min}(A|E)_\rho+H^{\varepsilon''}_{\max}(A|B)_\tau\ge-\log\frac1{\varepsilon'},\qquad\tau_{AB}=J(\mathcal T).$$
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A (Sec. 2.1 standing assumption) → C^A for a finite type A; operators Matrix A A C, bipartite operators on A × B (Kronecker order); reason: every finite-dimensional Hilbert space is isometric to C^d and all quantities are basis independent; same instances
--   - encoding: entropies with values in R ∪ {±∞} (log 0 = −∞, sup over an empty set) → EReal-valued entropies (published LeftoverQKD.minEntropy / smoothHmin, local Hmax, H2, smoothHmax); reason: Lean convention for the extended reals; no junk value of R-valued sSup, sInf or log enters; same instances
--   - encoding: ∫ dU over the normalized Haar measure on the full unitary group of H_A → Bochner integral against the published haarU A (Mathlib Haar measure on Matrix.unitaryGroup A C normalized to total mass 1); reason: the integrand is continuous on a compact group, hence integrable; same value
--   - reading: "for the same premises as in Theorem 4.1, but applied to the TPCPM T ∘ U_A, where U_A corresponds to a Haar random unitary channel" → the premise (58) displayed at the start of the proof: the Haar average of the decoupling error is ≤ ε; reason: the proof begins "By assumption we have (58)"
--   - encoding: H^δ_min(A|E)_ρ + H^{ε''}_max(A|B) ≥ −log(1/ε') (56) → −log(1/ε') − H^{ε''}_max ≤ H^δ_min in EReal; reason: identical whenever the printed sum is defined; for ε'' ≥ 1 the ball contains 0, so H^{ε''}_max = −∞ and H^δ_min = +∞ (δ ≥ ε''), the printed sum is +∞ + (−∞) and EReal's ⊥ + ⊤ = ⊥ would make a literal sum false; the subtraction form holds there, as the paper intends
-- source:
--   Dupuis, Berta, Wullschleger, Renner, One-Shot Decoupling, arXiv:1012.6044v3, Corollary 4.2, p. 17

import Mathlib
import Definitions.hex_c2.hex_0b.Def_OneShotDecoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

namespace OneShotDecoupling

/-- **Corollary 4.2**, p. 17, (57). For the premises of Theorem 4.1 applied to `T_{A→B} ∘ U_A` with
`U_A` a Haar-random unitary channel, i.e. (58)
`∫_{𝕌(A)} ‖T_{A→B}(U_A ρ_AE U_A†) − T_{A→B}(U_A ρ_A U_A†) ⊗ ρ_E‖₁ dU ≤ ε`, for any `ε', ε'' > 0`,
`H^{2√(6ε''+2ε)+2√ε'+ε''}_min(A|E)_ρ + H^{ε''}_max(A|B)_τ ≥ −log(1/ε')` with `τ_AB = J(T)`
(written as `−log(1/ε') − H^{ε''}_max ≤ H^δ_min`, as in Theorem 4.1). -/
theorem corollary_4_2 {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
    [DecidableEq E]
    (ρ : Matrix (A × E) (A × E) ℂ) (hρ : LeftoverQKD.IsState ρ)
    (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hT : IsTPCPM T) (ε : ℝ)
    (hdec : ∫ U, WildeQIT.traceNorm (applyFirst T (conjFirst (U : Matrix A A ℂ) ρ) -
        T ((U : Matrix A A ℂ) * QFairEx.ptraceRight ρ * (U : Matrix A A ℂ)ᴴ) ⊗ₖ
          QFairEx.ptraceLeft ρ) ∂(QAdvFew.PoQOracle.Supplement.haarU A) ≤ ε)
    (ε' ε'' : ℝ) (hε' : 0 < ε') (hε'' : 0 < ε'') :
    ((-Real.logb 2 (1 / ε') : ℝ) : EReal) - smoothHmax ε'' (choi T)
      ≤ LeftoverQKD.smoothHmin (2 * Real.sqrt (6 * ε'' + 2 * ε) + 2 * Real.sqrt ε' + ε'') ρ := by sorry

end OneShotDecoupling
