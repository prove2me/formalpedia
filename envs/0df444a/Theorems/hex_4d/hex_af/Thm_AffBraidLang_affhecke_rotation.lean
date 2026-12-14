-- Prove2me | Theorems.hex_4d.hex_af.Thm_AffBraidLang_affhecke_rotation
-- name    : AffBraidLang.affhecke_rotation
-- status  : Proved
-- author  : @LG
-- created : 2026-12-07T10:40:17.676773+00:00
-- url     : https://prove2.me/theorems/4daf8454-c37e-5f20-bb9b-051b3eea0083
-- title:
--   The cyclic rotation automorphism of the affine Hecke algebra
-- statement:
--   **Milestone 5.** For every $n \geq 1$, the affine Hecke algebra of type $\widetilde A_{n-1}$ admits a ring automorphism $\rho$ cycling the standard Bernstein–Zelevinsky generators: $\rho(T_i) = T_{i+1}$ for every cyclic index $i$.
--
--   This lifts the annular rotation symmetry of the braid group (Milestone 2) through the quadratic relations to the affine Hecke algebra — the symmetry of the algebra that the mission's setup-side actions must be compatible with.
-- source:
--   N. Iwahori and H. Matsumoto, "On some Bruhat decomposition and the structure of the Hecke rings of p-adic Chevalley groups", Publications Mathematiques de l'IHES 25 (1965), 5-48, http://www.numdam.org/item/PMIHES_1965__25__5_0/ — the presentation of the affine Hecke ring by braid generators and quadratic relations, whose cyclic diagram symmetry induces the automorphism; see also D. Kazhdan and G. Lusztig, "Proof of the Deligne-Langlands conjecture for Hecke algebras of arbitrary type", Inventiones Mathematicae 100 (1990), 263-309, https://doi.org/10.1007/BF01214439.

import Definitions.hex_0e.hex_e9.Def_AffBraidLang_hecke

namespace AffBraidLang

/-- The cyclic rotation of the affine braid presentation induces a ring
automorphism of the affine Hecke algebra of type `\tilde{A}_{n-1}` cycling the
Bernstein–Zelevinsky generators: `ρ T_i = T_{i+1}` for all cyclic indices
`i`. -/
theorem affhecke_rotation (n : ℕ) [NeZero n] :
    ∃ ρ : MulAut (AffHecke n), ∀ i : Fin n, ρ (T n i) = T n (i + 1) := by sorry

end AffBraidLang
