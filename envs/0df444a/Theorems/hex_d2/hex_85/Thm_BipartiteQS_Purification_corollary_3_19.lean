-- Prove2me | Theorems.hex_d2.hex_85.Thm_BipartiteQS_Purification_corollary_3_19
-- name    : BipartiteQS.Purification.corollary_3_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:00:27.316497+00:00
-- url     : https://prove2.me/theorems/d285d5d5-e5a9-5c30-b308-cf2cf2b4327e
-- title:
--   Corollary 3.19: for the flagged mixture $E_{LOq}=E_P^\infty=E_P\ge pS(\sigma_A)+(1-p)S(\alpha_A)$; $\omega$ locks $E_P$, $E_{LOq}$ from $\log d$ to $0$
-- statement:
--   1. Let $p\in[0,1]$, and let $\sigma_{AB}$ and $\alpha_{AB}$ be states on $\mathbb C^d\otimes\mathbb C^d$ supported on the symmetric and on the antisymmetric subspace, respectively. Let
--   $$\rho_{A'AB}=p|0\rangle\langle0|_{A'}\otimes\sigma_{AB}+(1-p)|1\rangle\langle1|_{A'}\otimes\alpha_{AB},$$
--   with the cut $A'A|B$. Then the limit $E_P^\infty(\rho_{A'AB})=\lim_nE_P(\rho_{A'AB}^{\otimes n})/n$ exists and
--   $$E_{LOq}(\rho_{A'AB})=E_P^\infty(\rho_{A'AB})=E_P(\rho_{A'AB})\ge pS(\sigma_A)+(1-p)S(\alpha_A).$$
--   2. For $d\ge2$, let
--   $$\omega_{A'AB}=\frac{d+1}{2d}|0\rangle\langle0|_{A'}\otimes\frac{2}{d(d+1)}P^{AB}_{\rm sym}+\frac{d-1}{2d}|1\rangle\langle1|_{A'}\otimes\frac{2}{d(d-1)}P^{AB}_{\rm anti},$$
--   with $P_{\rm sym}$, $P_{\rm anti}$ the projectors onto the symmetric and antisymmetric subspaces, and $\omega_{AB}=\operatorname{Tr}_{A'}\omega_{A'AB}$. Then $E_{LOq}(\omega_{A'AB})=E_P(\omega_{A'AB})=\log d$ and $E_{LOq}(\omega_{AB})=E_P(\omega_{AB})=0$.
--   3. Consequently neither entanglement of purification nor entanglement cost under LOq satisfies Non Lock.
--
--   Entropies and logarithms are in bits. $E_P$ and $E_{LOq}$ are as in Proposition 3.18.
--
--   Differences from the source:
--   - reading: weight $p$ (range not stated) → $0\le p\le1$; reason: $\rho_{A'AB}$ is a state
--   - reading: $d$ in $\omega$ (range not stated) → $d\ge2$; reason: the coefficient $\frac{2}{d(d-1)}$ requires $d\ge2$
--   - encoding: $E_{LOq}=E_P^\infty=E_P$ → $E_P(\rho^{\otimes n})/n$ tends to $E_P(\rho)$ (existence and value of $E_P^\infty$) and $E_{LOq}(\rho)=E_P(\rho)$ in $[0,\infty]$; reason: the same chain of equalities, with the regularisation as a limit
--   - encoding: "do not satisfy Non Lock" → negation of Non Lock (Table 3.2) for $E_P$ (as a $[0,\infty]$-valued measure) and for $E_{LOq}$, with $\operatorname{Rank}\rho_{A'}$ the matrix rank and $\log$ base 2; reason: Table 3.2's definition
--   - reading: $E_{LOq}$ as printed in Table 3.1 → the published `EntPurification.ELOq` (singlets per copy, $o(n)$ qubits, Bures accuracy); reason: as in Proposition 3.18
--   - encoding: $E_P=\min S(AE)$ → the published `EntPurification.Ep` (infimum over purifications); reason: as in Proposition 3.18
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Corollary 3.19, p. 118

import Mathlib
import Definitions.hex_31.hex_54.Def_EntPurification_Basic
import Definitions.hex_1b.hex_82.Def_EntPurification_Measures
import Definitions.hex_ef.hex_a6.Def_EntPurification_LOq
import Definitions.hex_4d.hex_52.Def_BipartiteQS_Purification_Basic

/-!
Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1, Corollary 3.19, pp. 118–119 (PDF 145–146).
-/

open Filter Topology
open scoped ENNReal

namespace BipartiteQS.Purification

open EntPurification

/-- **Corollary 3.19.**
1. Let `ρ_{A'AB} = p |0⟩⟨0|_{A'} ⊗ σ_{AB} + (1 − p) |1⟩⟨1|_{A'} ⊗ α_{AB}` (cut `A'A | B`) with
   `p ∈ [0, 1]` and states `σ`, `α` on `ℂ^d ⊗ ℂ^d` supported on the symmetric and the antisymmetric
   subspace, respectively. Then `E_LOq(ρ) = E_P^∞(ρ) = E_P(ρ) ≥ p S(σ_A) + (1 − p) S(α_A)`:
   the sequence `E_P(ρ^{⊗n})/n` converges to `E_P(ρ)`, `E_LOq(ρ) = E_P(ρ)`, and
   `E_P(ρ) ≥ p S(σ_A) + (1 − p) S(α_A)`.
2. For `d ≥ 2` and `ω_{A'AB}` as on p. 119: `E_LOq(ω_{A'AB}) = E_P(ω_{A'AB}) = log₂ d` and
   `E_LOq(ω_{AB}) = E_P(ω_{AB}) = 0`, where `ω_{AB} = Tr_{A'} ω_{A'AB}`.
3. Hence neither `E_P` nor `E_LOq` satisfies Non Lock. -/
theorem corollary_3_19 :
    (∀ (d : ℕ) (p : ℝ) (σ α : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ),
      0 ≤ p → p ≤ 1 →
      WildeQIT.IsDensityOperator σ → WildeQIT.IsDensityOperator α →
      SupportedOnSym σ → SupportedOnAnti α →
      Tendsto (fun n : ℕ => Ep (tensorPow (flagged p σ α) n) / n) atTop
          (𝓝 (Ep (flagged p σ α))) ∧
        ELOq (flagged p σ α) = ENNReal.ofReal (Ep (flagged p σ α)) ∧
        p * S (margA σ) + (1 - p) * S (margA α) ≤ Ep (flagged p σ α)) ∧
    (∀ d : ℕ, 2 ≤ d →
      ELOq (omega d) = ENNReal.ofReal (Real.logb 2 d) ∧
      Ep (omega d) = Real.logb 2 d ∧
      ELOq (omegaAB d) = 0 ∧
      Ep (omegaAB d) = 0) ∧
    ¬ NonLock (fun ρ => ENNReal.ofReal (Ep ρ)) ∧
    ¬ NonLock (fun ρ => ELOq ρ) := by sorry

end BipartiteQS.Purification
