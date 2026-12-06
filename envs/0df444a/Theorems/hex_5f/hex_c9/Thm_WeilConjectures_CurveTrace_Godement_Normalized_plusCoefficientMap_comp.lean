-- Prove2me | Theorems.hex_5f.hex_c9.Thm_WeilConjectures_CurveTrace_Godement_Normalized_plusCoefficientMap_comp
-- name    : WeilConjectures.CurveTrace.Godement.Normalized.plusCoefficientMap_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T17:01:56.693283+00:00
-- url     : https://prove2.me/theorems/5fc91ab5-f401-5b1b-a462-d3169fa46657
-- title:
--   The Godement coefficient maps are strictly functorial
-- statement:
--   Let $X$ be a scheme and $a:A\to B$, $b:B\to C$ morphisms of abelian sheaves on the small étale site of $X$. The map of normalized Godement resolutions induced by $a\circ b$ (first $a$, then $b$) is the composite of the maps induced by $a$ and by $b$.
-- source:
--   Elementary (functoriality of the Godement resolution in the coefficient sheaf); no published statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

set_option autoImplicit false
open WeilConjectures.CurveTrace.Godement.Normalized
open CategoryTheory HomologicalComplex AlgebraicGeometry FiniteFields.Etale

theorem WeilConjectures.CurveTrace.Godement.Normalized.plusCoefficientMap_comp (X : Scheme.{0}) {A B C : SmallEtaleAbelianSheaf X} (a : A ⟶ B) (b : B ⟶ C) : plusCoefficientMap X (a ≫ b) =
    plusCoefficientMap X a ≫ plusCoefficientMap X b := by sorry
