-- Prove2me | Theorems.hex_6c.hex_17.Thm_WeilConjectures_TraceFormula_Finiteness_exists_lcc_basicOpen
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_lcc_basicOpen
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:57:02.284914+00:00
-- url     : https://prove2.me/theorems/6c175319-abb4-5dcb-82c1-c21d6e7fe6b7
-- title:
--   A constructible torsion sheaf on the projective line over a domain is finite locally constant on a basic open of the affine line
-- statement:
--   Let $A$ be a domain and $F$ a constructible torsion étale sheaf on $\mathbb P^1_A$. There is a nonzero $f_0\in A[X]$ such that the pullback of $F$ to $\operatorname{Spec}A[X][1/f_0]\subseteq\mathbb A^1_A\subseteq\mathbb P^1_A$ is finite locally constant.
-- source:
--   Auxiliary lemma of this formalization (étale sheaves, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_5f.hex_cd.Def_FiniteFields_Etale_CohomologyComplement
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification
import Definitions.hex_b4.hex_a5.Def_WeilConjectures_Etale_ProjLineCharts
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Polynomial
open WeilConjectures.ProjLine
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.TraceFormula.Finiteness.exists_lcc_basicOpen {A : Type u} [CommRing A] [IsDomain A]
    {F : SmallEtaleAbelianSheaf (P1 A)} (hF : IsConstructibleTorsion F) :
    ∃ f₀ : A[X], f₀ ≠ 0 ∧ IsFiniteLocallyConstant ((smallEtalePullback
      (Spec.map (CommRingCat.ofHom (algebraMap A[X] (Localization.Away f₀))) ≫ P1.ιU A)).obj F) := by sorry
