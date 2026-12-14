-- Prove2me | Theorems.hex_56.hex_45.Thm_AffBraidLang_affhecke_v1_specialization
-- name    : AffBraidLang.affhecke_v1_specialization
-- status  : Proved
-- author  : @LG
-- created : 2026-12-07T10:38:37.678658+00:00
-- url     : https://prove2.me/theorems/56454539-92c8-507a-b790-8a202e01973b
-- title:
--   Iwahori specialization: a surjection from the affine Hecke algebra onto the group algebra of the affine Weyl group at $v = 1$
-- statement:
--   **Milestone 4.** For every $n \geq 1$ there exists a ring homomorphism $F$ from the affine Hecke algebra of type $\widetilde A_{n-1}$ onto the group algebra $\mathbb{Z}[\mathrm{AffWeyl}\ n]$ of the affine Weyl group which is surjective and maps each standard generator $T_i$ to the group-algebra generator of the corresponding Coxeter generator.
--
--   This is the surjectivity direction of Iwahori's specialization at $v = 1$: evaluating the Laurent polynomial parameter at $q = 1$ and projecting to the affine Weyl group. It is the classical bridge from affine Hecke algebras to Weyl-group data.
-- source:
--   N. Iwahori and H. Matsumoto, "On some Bruhat decomposition and the structure of the Hecke rings of p-adic Chevalley groups", Publications Mathematiques de l'IHES 25 (1965), 5-48, http://www.numdam.org/item/PMIHES_1965__25__5_0/ — the specialization of the affine Hecke ring at $v = 1$, giving the group algebra of the affine Weyl group; the surjectivity and generator mapping formalized here.

import Definitions.hex_69.hex_63.Def_AffBraidLang_special

namespace AffBraidLang

/-- Iwahori's specialization theorem (surjectivity direction): evaluating the
Laurent polynomial parameter at `v = 1` and projecting to the affine Weyl
group induces a surjective ring homomorphism from the affine Hecke algebra of
type `\tilde{A}_{n-1}` onto the group algebra of the affine Weyl group, mapping each
standard generator `T_i` to the corresponding group-algebra generator. -/
theorem affhecke_v1_specialization (n : ℕ) [NeZero n] :
    ∃ F : AffHecke n →+* MonoidAlgebra ℤ (AffWeyl n),
      Function.Surjective F ∧
      ∀ i : Fin n, F (T n i) = MonoidAlgebra.of ℤ (AffWeyl n) (genW n i) := by sorry

end AffBraidLang
