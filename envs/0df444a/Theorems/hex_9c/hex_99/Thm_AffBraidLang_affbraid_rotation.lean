-- Prove2me | Theorems.hex_9c.hex_99.Thm_AffBraidLang_affbraid_rotation
-- name    : AffBraidLang.affbraid_rotation
-- status  : Proved
-- author  : @LG
-- created : 2026-12-07T10:36:17.21907+00:00
-- url     : https://prove2.me/theorems/9c9928d0-03c5-5d7e-b2dd-77815981d2e6
-- title:
--   The cyclic rotation automorphism of the affine braid group
-- statement:
--   **Milestone 2.** For every $n \geq 1$, the affine braid group of type $\widetilde A_{n-1}$ admits an automorphism $\rho$ cycling the standard generators: $\rho(\sigma_i) = \sigma_{i+1}$ for every cyclic index $i$.
--
--   This is the annular rotation symmetry of the affine braid group — the cyclic symmetry of the affine diagram $\widetilde A$ — one of the two symmetries the mission's setup must respect.
-- source:
--   Classical: the cyclic symmetry of the affine Coxeter diagram of type Ã induces an automorphism of the corresponding Artin (braid) group; see P. Deligne, "Les immeubles des groupes de tresses généralisés", Inventiones Mathematicae 17 (1972), 273-302, https://doi.org/10.1007/BF01403155. for the braid groups of Coxeter groups.

import Definitions.hex_aa.hex_25.Def_AffBraidLang_core

namespace AffBraidLang

/-- The affine braid group of type `\tilde{A}_{n-1}` admits an automorphism cycling
the standard generators, i.e. a group automorphism `ρ` with
`ρ σ_i = σ_{i+1}` for all cyclic indices `i`. -/
theorem affbraid_rotation (n : ℕ) [NeZero n] :
    ∃ ρ : MulAut (AffBraid n), ∀ i : Fin n, ρ (gen n i) = gen n (i + 1) := by sorry

end AffBraidLang
