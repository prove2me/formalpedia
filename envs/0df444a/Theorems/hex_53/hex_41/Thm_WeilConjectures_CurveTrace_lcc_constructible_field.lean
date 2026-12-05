-- Prove2me | Theorems.hex_53.hex_41.Thm_WeilConjectures_CurveTrace_lcc_constructible_field
-- name    : WeilConjectures.CurveTrace.lcc_constructible_field
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:33:01.426133+00:00
-- url     : https://prove2.me/theorems/5341379c-d89c-565d-9b94-d4726096e6f8
-- title:
--   On the spectrum of a field, a constructible torsion étale sheaf is finite locally constant
-- statement:
--   Let $K$ be a field and $F$ an abelian sheaf on the small étale site of $\operatorname{Spec}K$ which is constructible and torsion. Then $F$ is finite locally constant.
-- source:
--   Standard property of constructible sheaves on a point. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
universe u
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.CurveTrace.lcc_constructible_field {K : Type u} [Field K]
    {F : SmallEtaleAbelianSheaf (Spec (CommRingCat.of K))}
    (hF : IsConstructibleTorsion F) : IsFiniteLocallyConstant F := by sorry
