-- Prove2me | Theorems.hex_6f.hex_a9.Thm_HarrowNielsenRobust_eq_72
-- name    : HarrowNielsenRobust.eq_72
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:14.502455+00:00
-- url     : https://prove2.me/theorems/6fa94c28-a32a-5697-9313-3d4d2d39401d
-- title:
--   Eq. (72) — the independently depolarized gate is separability-preserving for $p\ge\sqrt{R_r(U)}/(1+\sqrt{R_r(U)})$
-- statement:
--   Let $U$ be a two-qubit unitary and $R=R_r(U)$. (i) $(\mathcal D\otimes\mathcal I)\circ U$ and $(\mathcal I\otimes\mathcal D)\circ U$ are separability-preserving. (ii) For $0\le p\le1$, the gate $\mathcal E_p$ of Eq. (70) (each qubit independently depolarized with probability $p$ after $U$) is separability-preserving whenever $p\ge\sqrt R/(1+\sqrt R)$. (iii) For $R\ne1$ this threshold equals the printed $(R-\sqrt R)/(R-1)$, and for $R=8$ (the cnot) it is $(8-\sqrt8)/7\approx0.74$.
--
--   Differences from the source:
--   - reading: "this becomes true when p²/(1−p)² = R_r(U)" → sufficient condition p²/(1−p)² ≥ R_r(U), i.e. p ≥ √R/(1+√R); reason: separability of U + tD is upward closed in t (D is separable); the paper's conclusion (72) is an inequality in p
--   - encoding: threshold (R_r − √R_r)/(R_r − 1) → √R/(1 + √R), with the equality to the printed form stated for R ≠ 1; reason: the printed form is 0/0 at R_r(U) = 1; the two agree whenever R ≠ 1
--   - encoding: R_r(U) → (randomRob (adU U)).toReal; reason: finite for unitaries
--   - encoding: two-qubit system → Fin 2 × Fin 2; reason: a qubit is ℂ^{Fin 2}
-- source:
--   arXiv:quant-ph/0301108v1, Eq. (72), p. 11

import Mathlib
import Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness
import Definitions.hex_9c.hex_be.Def_HarrowNielsenRobust_Gates

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Eq. (72), arXiv:quant-ph/0301108v1, p. 11. For a two-qubit unitary `U`, with `R = R_r(U)`:
(i) `(D ⊗ I) ∘ U` and `(I ⊗ D) ∘ U` are separability-preserving; (ii) the independently depolarized
gate `E` of Eq. (70) is separability-preserving whenever `p ≥ √R/(1 + √R)` (`0 ≤ p ≤ 1`);
(iii) for `R ≠ 1` this threshold is the printed `(R − √R)/(R − 1)`, and for `R = 8` it is
`(8 − √8)/7`. -/
theorem eq_72 (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    IsSP (depolA (Fin 2) (Fin 2) ∘ₗ adU U) ∧ IsSP (depolB (Fin 2) (Fin 2) ∘ₗ adU U) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      Real.sqrt (randomRob (adU U)).toReal / (1 + Real.sqrt (randomRob (adU U)).toReal) ≤ p →
        IsSP (noisyGate U p)) ∧
    ((randomRob (adU U)).toReal ≠ 1 →
      ((randomRob (adU U)).toReal - Real.sqrt (randomRob (adU U)).toReal) /
          ((randomRob (adU U)).toReal - 1) =
        Real.sqrt (randomRob (adU U)).toReal / (1 + Real.sqrt (randomRob (adU U)).toReal)) ∧
    (randomRob (adU U) = 8 →
      Real.sqrt (randomRob (adU U)).toReal / (1 + Real.sqrt (randomRob (adU U)).toReal) =
        (8 - Real.sqrt 8) / 7) := by sorry

end HarrowNielsenRobust
