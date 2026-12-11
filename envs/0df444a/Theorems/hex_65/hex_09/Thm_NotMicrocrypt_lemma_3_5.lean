-- Prove2me | Theorems.hex_65.hex_09.Thm_NotMicrocrypt_lemma_3_5
-- name    : NotMicrocrypt.lemma_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:04.789879+00:00
-- url     : https://prove2.me/theorems/65099a35-935d-5d7b-9336-239787b1c3d0
-- title:
--   Lemma 3.5 (Qsample identities) — $B=\langle P^+|Q^+\rangle$, $H=\||P^+\rangle-|Q^+\rangle\|_2$, $H^2=2-2B$, triangle inequality
-- statement:
--   For probability distributions $P,Q$ on the same finite set:
--   - $B(P,Q)=\langle P^+|Q^+\rangle$;
--   - $H(P,Q)=\||P^+\rangle-|Q^+\rangle\|_2$;
--   - $H^2(P,Q)=2-2B(P,Q)$.
--
--   In particular, $H$ satisfies the triangle inequality: $H(P,R)\le H(P,Q)+H(Q,R)$ for a third distribution $R$. The Hellinger distance has no factor $1/2$.
--
--   Differences from the source: none.
-- source:
--   Gulati, Khurana, Tomer, How Not to Build Microcrypt, arXiv:2609.30253v1, Lemma 3.5, p. 13

import Mathlib
import Definitions.hex_6c.hex_4b.Def_NotMicrocrypt_Dist

open scoped BigOperators Matrix ComplexOrder

namespace NotMicrocrypt

/-- **Lemma 3.5 (Qsample identities)**, arXiv:2609.30253v1, p. 13. For probability distributions
`P, Q` on the same finite set, `B(P, Q) = ⟨P⁺|Q⁺⟩`, `H(P, Q) = ‖|P⁺⟩ − |Q⁺⟩‖₂`,
`H²(P, Q) = 2 − 2B(P, Q)`. In particular, `H` satisfies the triangle inequality (stated for a third
distribution `R`). Four conjuncts, in the printed order. -/
theorem lemma_3_5 {X : Type} [Fintype X] (P Q R : X → ℝ)
    (hP : IsDist P) (hQ : IsDist Q) (hR : IsDist R) :
    ((bhatt P Q : ℂ) = inner (qsample P) (qsample Q)) ∧
    hell P Q = norm2 (qsample P - qsample Q) ∧
    hell P Q ^ 2 = 2 - 2 * bhatt P Q ∧
    hell P R ≤ hell P Q + hell Q R := by sorry

end NotMicrocrypt
