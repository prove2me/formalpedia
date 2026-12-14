-- Prove2me | Theorems.hex_52.hex_a4.Thm_AutLimits_proposition_9
-- name    : AutLimits.proposition_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:18:08.183616+00:00
-- url     : https://prove2.me/theorems/52a4335e-e8c2-5622-9ff2-9d0b9f07b02f
-- title:
--   Proposition 9 (p. 62) — No proper subgroup of G2(2) larger than Siegel parabolic P(6, F2)
-- statement:
--   **Proposition 9** (arXiv:2609.19250v1, p. 62). For the maximal subgroup G2(2) < Sp(6,F2) of Definition 41 and every K ≤ G2(2): if |K| > |P(6,F2)| (= 10752) then K = G2(2).
--
--   Conventions: binary symplectic model of Clifford-level logical groups ($\mathrm{PCl}_k\cong\mathrm{Sp}(2k,\mathbb F_2)$, $(x\,|\,z)$ order, $P(2k,\mathbb F_2)=P_z$, $U(2k,\mathbb F_2)=U_z$, $\mathrm{GL}(k,\mathbb F_2)=\{\mathrm{diag}(A,A^{-\top})\}$); every code has $n\ge k\ge1$.
--
--   Differences from the source:
--   - encoding: G₂(2) < Sp(6,F₂), an arbitrary representative of the unique conjugacy class → G2two, the representative ⟨CZ₁₂S₃, H₁CX₂₃CX₁₂CX₃₂⟩ of Eq. (C3); reason: the statement is invariant under conjugation
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Proposition 9, p. 62

import Mathlib
import Definitions.hex_a7.hex_b9.Def_AutLimits_Gates

set_option autoImplicit false

open Matrix Pointwise

namespace AutLimits

/-- **Proposition 9** (no proper subgroup of `G₂(2)` larger than the Siegel parabolic `P(6, F₂)`;
arXiv:2609.19250v1, p. 62). If `K ≤ G₂(2)` with `|K| > |P(6, F₂)|`, then `K = G₂(2)`. -/
theorem proposition_9 (K : Subgroup (Sp (Fin 3))) (hK : K ≤ G2two)
    (hcard : Nat.card (P (Fin 3)) < Nat.card K) : K = G2two := by sorry

end AutLimits
