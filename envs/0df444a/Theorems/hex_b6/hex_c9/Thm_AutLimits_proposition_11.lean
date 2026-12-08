-- Prove2me | Theorems.hex_b6.hex_c9.Thm_AutLimits_proposition_11
-- name    : AutLimits.proposition_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:40:35.463941+00:00
-- url     : https://prove2.me/theorems/b6c971f2-13f0-5185-810f-6226dc13e0a5
-- title:
--   Proposition 11 (p. 64) — Maximal irreducible subgroups of binary symplectic group no smaller than Siegel parabolic
-- statement:
--   **Proposition 11** (arXiv:2609.19250v1, p. 64). For every k ≥ 3 and every maximal subgroup G of Sp(2k,F2) that is irreducible on F2^{2k} with |G| ≥ |P(2k,F2)|: G is Sp(2k,F2)-conjugate to O+(2k,F2) or O−(2k,F2), or k = 3 and G is conjugate to G2(2) ≅ PSU3(3) ⋊ C2; conversely O+(2k,F2), O−(2k,F2) (all k ≥ 3) and G2(2) (k = 3) are maximal, irreducible and of order ≥ |P(2k,F2)|.
--
--   Conventions: binary symplectic model of Clifford-level logical groups ($\mathrm{PCl}_k\cong\mathrm{Sp}(2k,\mathbb F_2)$, $(x\,|\,z)$ order, $P(2k,\mathbb F_2)=P_z$, $U(2k,\mathbb F_2)=U_z$, $\mathrm{GL}(k,\mathbb F_2)=\{\mathrm{diag}(A,A^{-\top})\}$); every code has $n\ge k\ge1$.
--
--   Differences from the source:
--   - encoding: "for all k ≥ 3, together with G₂(2) for k = 3" → two clauses: k ≥ 4 (O₊ or O₋) and k = 3 on Sp(6,F₂) (O₊, O₋ or G2two); plus the converse that each listed group is maximal, irreducible and of order ≥ |P(2k,F₂)|; reason: the k = 3 representative lives in Sp(Fin 3); "are, up to conjugacy, …" asserts both inclusions
--   - encoding: G₂(2) < Sp(6,F₂), an arbitrary representative of the unique conjugacy class → G2two, the representative ⟨CZ₁₂S₃, H₁CX₂₃CX₁₂CX₃₂⟩ of Eq. (C3); reason: the statement is invariant under conjugation
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Proposition 11, p. 64

import Mathlib
import Definitions.hex_6b.hex_e6.Def_AutLimits_Aschbacher

set_option autoImplicit false

open Matrix Pointwise

namespace AutLimits

/-- **Proposition 11** (maximal irreducible subgroups of the binary symplectic group no smaller than
the Siegel parabolic; arXiv:2609.19250v1, p. 64). For `k ≥ 3`, the maximal irreducible subgroups
`G` of `Sp(2k, F₂)` with `|G| ≥ |P(2k, F₂)|` are, up to conjugacy, `O₊(2k, F₂)` and `O₋(2k, F₂)`
for all `k ≥ 3`, together with `PSU₃(3) ⋊ C₂ ≅ G₂(2)` for `k = 3`. (Both directions: every such `G`
is conjugate to one of these, and each of these is maximal, irreducible and of order at least
`|P(2k, F₂)|`.) -/
theorem proposition_11 :
    (∀ k : ℕ, 4 ≤ k → ∀ G : Subgroup (Sp (Fin k)), IsCoatom G → ¬ IsReducible G →
      Nat.card (P (Fin k)) ≤ Nat.card G → ConjEq ⊤ G (Oplus k) ∨ ConjEq ⊤ G (Ominus k)) ∧
    (∀ G : Subgroup (Sp (Fin 3)), IsCoatom G → ¬ IsReducible G →
      Nat.card (P (Fin 3)) ≤ Nat.card G →
      ConjEq ⊤ G (Oplus 3) ∨ ConjEq ⊤ G (Ominus 3) ∨ ConjEq ⊤ G G2two) ∧
    (∀ k : ℕ, 3 ≤ k → IsCoatom (Oplus k) ∧ ¬ IsReducible (Oplus k) ∧
      Nat.card (P (Fin k)) ≤ Nat.card (Oplus k)) ∧
    (∀ k : ℕ, 3 ≤ k → IsCoatom (Ominus k) ∧ ¬ IsReducible (Ominus k) ∧
      Nat.card (P (Fin k)) ≤ Nat.card (Ominus k)) ∧
    (IsCoatom G2two ∧ ¬ IsReducible G2two ∧ Nat.card (P (Fin 3)) ≤ Nat.card G2two) := by sorry

end AutLimits
