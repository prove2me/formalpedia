-- Prove2me | Theorems.hex_6d.hex_e6.Thm_HKA_affine_hecke_tilde_A1_has_finite_identity_basis
-- name    : HKA.affine_hecke_tilde_A1_has_finite_identity_basis
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T19:03:05.363604+00:00
-- url     : https://prove2.me/theorems/6de6b9c4-ab28-55f7-8f23-6d9152fcfcad
-- title:
--   The affine Hecke algebra of type $\widetilde A_1$ has a finite basis of its polynomial identities
-- statement:
--   **The open-problem goal of this mission.** For every field $K$ and every unit $q \in K^\times$, the affine Hecke algebra of type $\widetilde A_1$ with parameter $q$ — two generators $T_0, T_1$ with the quadratic relations $(T_i - q)(T_i + 1) = 0$ and no braid relation, i.e. the Hecke algebra of the infinite dihedral group — satisfies the Specht property: there is a finite set of polynomials whose $T$-ideal is exactly the set of polynomial identities of $H(\widetilde A_1, q)$.
--
--   This replaces `HKA.affine_hecke_A1_has_finite_identity_basis`, whose underlying algebra was mistakenly presented with the braid relation $T_0 T_1 T_0 = T_1 T_0 T_1$ (that presentation defines the finite Hecke algebra of type $A_2$); the old theorem is deprecated. With the corrected algebra the statement content is unchanged in kind — Specht finiteness for the rank-one affine Hecke algebra.
--
--   Status, precisely: over fields of characteristic $0$ this is a theorem of Kemer (1987/88) — his solution of the Specht problem covers every associative $K$-algebra — so a proof here means formalizing Kemer (or finding a direct identity computation); over fields of positive characteristic the statement is open, the known counterexamples to the Specht problem do not decide this algebra, and a disproof is a legitimate resolution.
-- source:
--   Open problem (no prior result for the rank-one affine Hecke algebra in positive characteristic; over characteristic $0$ it follows from the Kemer theorem on the Specht problem). N. Iwahori and H. Matsumoto, "On some Bruhat decomposition and the structure of the Hecke rings of p-adic Chevalley groups", Publications Mathematiques de l'IHES 25 (1965), 5-48, http://www.numdam.org/item/PMIHES_1965__25__5_0/

import Mathlib
import Definitions.hex_14.hex_00.Def_HKA_Identities
import Definitions.hex_b6.hex_73.Def_HKA_AffineHeckeTildeA1
import Definitions.hex_0c.hex_bb.Def_HKA_Specht

namespace HKA

/-- The affine Hecke algebra of type $\widetilde A_1$ with parameter $q$ over a
field $K$ has a finite basis of its polynomial identities: there is a finite
$F \subseteq K\langle x_0, x_1, \dots \rangle$ whose $T$-ideal is exactly the set
of polynomial identities of $H(\widetilde A_1, q)$. -/
theorem affine_hecke_tilde_A1_has_finite_identity_basis (K : Type) [Field K] (q : Kˣ) :
    HasFiniteIdentityBasis K (AffineHeckeTildeA1 K q) := by
  sorry

end HKA
