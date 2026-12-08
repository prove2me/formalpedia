-- Prove2me | Theorems.hex_4e.hex_8a.Thm_AutLimits_lemma_12
-- name    : AutLimits.lemma_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:15:03.690461+00:00
-- url     : https://prove2.me/theorems/4e8aceaa-598f-5fa7-ac34-c6c7181d9aec
-- title:
--   Lemma 12 (p. 69) — Order-uniqueness of the Siegel parabolic subgroup
-- statement:
--   **Lemma 12** (arXiv:2609.19250v1, p. 69). For every k ≥ 1 with k ≠ 2 and every proper subgroup G < Sp(2k,F2) with |G| = |P(2k,F2)|, G is Sp(2k,F2)-conjugate to P(2k,F2).
--
--   Conventions: binary symplectic model of Clifford-level logical groups ($\mathrm{PCl}_k\cong\mathrm{Sp}(2k,\mathbb F_2)$, $(x\,|\,z)$ order, $P(2k,\mathbb F_2)=P_z$, $U(2k,\mathbb F_2)=U_z$, $\mathrm{GL}(k,\mathbb F_2)=\{\mathrm{diag}(A,A^{-\top})\}$); every code has $n\ge k\ge1$.
--
--   Differences from the source: none.
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Lemma 12, p. 69

import Mathlib
import Definitions.hex_56.hex_3f.Def_AutLimits_Symplectic

set_option autoImplicit false

open Matrix Pointwise

namespace AutLimits

/-- **Lemma 12** (order-uniqueness of the Siegel parabolic subgroup; arXiv:2609.19250v1, p. 69).
If `G < Sp(2k, F₂)` and `|G| = |P(2k, F₂)|`, with `k ≠ 2`, then `G` is conjugate to `P(2k, F₂)`
inside `Sp(2k, F₂)`. (The standing assumption `k ≥ 1` is kept.) -/
theorem lemma_12 (k : ℕ) (hk : 1 ≤ k) (hk2 : k ≠ 2) (G : Subgroup (Sp (Fin k))) (hG : G ≠ ⊤)
    (hcard : Nat.card G = Nat.card (P (Fin k))) : ConjEq ⊤ G (P (Fin k)) := by sorry

end AutLimits
