-- Prove2me | Theorems.hex_d2.hex_4d.Thm_CoverDenseAlt_prim_eq
-- name    : CoverDenseAlt.prim_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:59:46.831548+00:00
-- url     : https://prove2.me/theorems/d24d53d6-d9e0-5764-8724-03cac75bbe77
-- title:
--   Cover Dense Alt: prim eq
-- statement:
--   The Cover Dense Alt construction uses the prim eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/KillsOverOfSquareZeroIdeal.lean#L175-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/KillsOverOfSquareZeroIdeal.lean#L175-L224

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_62.hex_55.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SquareZeroDeformationAdditivity
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Definitions.hex_b2.hex_e8.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_KillsOverOfSquareZeroIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open TensorProduct
open CoverDenseAlt

theorem CoverDenseAlt.prim_eq {B M : Type} [CommRing B] [AddCommGroup M] (d : AddMonoidAlgebra B M) (e : B)
    (h : (Bialgebra.comulAlgHom B (AddMonoidAlgebra B M)) d +
      algebraMap B (AddMonoidAlgebra B M ⊗[B] AddMonoidAlgebra B M) e =
      (Algebra.TensorProduct.includeLeft : _ →ₐ[B] AddMonoidAlgebra B M ⊗[B] AddMonoidAlgebra B M) d +
      (Algebra.TensorProduct.includeRight : _ →ₐ[B] AddMonoidAlgebra B M ⊗[B] AddMonoidAlgebra B M) d) :
    d = algebraMap B _ e := by sorry
