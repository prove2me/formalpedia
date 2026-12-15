-- Prove2me | Theorems.hex_6e.hex_80.Thm_AffBraidLang_affbraid_epi_affweyl
-- name    : AffBraidLang.affbraid_epi_affweyl
-- status  : Proved
-- author  : @LG
-- created : 2026-12-07T10:34:47.064332+00:00
-- url     : https://prove2.me/theorems/6e807749-6a8a-56d6-826f-bb75ecd02d58
-- title:
--   The affine braid group surjects onto the affine Weyl group of type $\widetilde A_{n-1}$
-- statement:
--   **Milestone 1.** For every $n \geq 1$ there exists a group homomorphism $f$ from the affine braid group of type $\widetilde A_{n-1}$ onto the affine Weyl group of type $\widetilde A_{n-1}$ that is surjective and maps each braid generator $\sigma_i$ to the corresponding Coxeter generator.
--
--   This is the canonical projection killing the involution relations — the map underlying the Iwahori specialization (Milestone 4) and the comparison between braid-level and Weyl-level data.
-- source:
--   N. Iwahori and H. Matsumoto, "On some Bruhat decomposition and the structure of the Hecke rings of p-adic Chevalley groups", Publications Mathematiques de l'IHES 25 (1965), 5-48, http://www.numdam.org/item/PMIHES_1965__25__5_0/ — the affine Weyl group as the quotient of the affine braid group by the involution relations. P. Deligne, "Les immeubles des groupes de tresses généralisés", Inventiones Mathematicae 17 (1972), 273-302, https://doi.org/10.1007/BF01403155.

import Definitions.hex_aa.hex_25.Def_AffBraidLang_core

namespace AffBraidLang

/-- The canonical projection from the affine braid group of type `\tilde{A}_{n-1}` to
the affine Weyl group of type `\tilde{A}_{n-1}` is surjective and maps each braid
generator to the corresponding Coxeter generator. -/
theorem affbraid_epi_affweyl (n : ℕ) [NeZero n] :
    ∃ f : AffBraid n →* AffWeyl n, Function.Surjective f ∧
      ∀ i : Fin n, f (gen n i) = genW n i := by sorry

end AffBraidLang
