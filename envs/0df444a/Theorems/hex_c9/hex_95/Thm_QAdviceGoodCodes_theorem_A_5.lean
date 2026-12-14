-- Prove2me | Theorems.hex_c9.hex_95.Thm_QAdviceGoodCodes_theorem_A_5
-- name    : QAdviceGoodCodes.theorem_A_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:58:43.881276+00:00
-- url     : https://prove2.me/theorems/c995d67c-6a80-5d32-a92e-e94f291c1f09
-- title:
--   Theorem A.5 (p. 30): duality of multiplicity codes and generalized multiplicity codes
-- statement:
--   Let $\mathbb F$ be a field, $s\ge1$ and $\alpha_1,\dots,\alpha_n\in\mathbb F$ distinct. There exist invertible matrices $U_1,\dots,U_n\in\mathbb F^{s\times s}$ such that for every positive integer $k<sn$,
--   $$\mathrm{Mult}_{s,\mathbb F}(\alpha_1,\dots,\alpha_n;k)=\mathrm{GM}_{s,\mathbb F}(U_1,\dots,U_n;\alpha_1,\dots,\alpha_n;sn-k)^\perp .$$
--   The matrices do not depend on $k$.
--
--   Differences from the source:
--   - generalization: 𝔽_q a (finite) field → any field F; reason: the proof is linear algebra over F together with the multiplicity Schwartz-Zippel bound (Lemma A.1), valid over every field; the finite field 𝔽_q is a special case
-- source:
--   arXiv:2602.09385v2, Theorem A.5, p. 30

import Mathlib
import Definitions.hex_96.hex_1f.Def_QAdviceGoodCodes_Codes

set_option autoImplicit false

namespace QAdviceGoodCodes

/-- **Theorem A.5 (Duality of GM codes)** (arXiv:2602.09385v2, p. 30). Let `F` be a field,
`s ≥ 1` and `α_1, …, α_n ∈ F` distinct. Then there exist invertible matrices
`U_1, …, U_n ∈ F^{s×s}` such that for every positive integer `k < sn`,
`Mult_{s,F}(α_1, …, α_n; k) = GM_{s,F}(U_1, …, U_n; α_1, …, α_n; sn − k)^⊥`. -/
theorem theorem_A_5 (F : Type) [Field F] (s : ℕ) (hs : 1 ≤ s) (n : ℕ) (α : Fin n → F)
    (hα : Function.Injective α) :
    ∃ U : Fin n → Matrix (Fin s) (Fin s) F, (∀ i, IsUnit (U i).det) ∧
      ∀ k : ℕ, 0 < k → k < s * n → multCode s α k = dual (gmCode s U α (s * n - k)) := by sorry

end QAdviceGoodCodes
