-- Prove2me | Theorems.hex_c3.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_Ref_pjSys_val_mk
-- name    : GlobalTheory.CompanionTheory.Ar.Ref.pjSys_val_mk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:18:05.664256+00:00
-- url     : https://prove2.me/theorems/c32c15a0-b524-5b9a-ada1-26c444d26c1c
-- title:
--   Ref: pj Sys val mk
-- statement:
--   The Ref construction uses the pj Sys val mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/OverLaUnique.lean#L160-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/OverLaUnique.lean#L160-L163

import Mathlib
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_62.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_WchartLePreimage
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_59.hex_33.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_ValNeBot
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ref
open NumberField IsDedekindDomain IsLocalRing Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
variable [StarRing (𝓞 E)]
omit [StarRing (𝓞 E)]

theorem GlobalTheory.CompanionTheory.Ar.Ref.pjSys_val_mk (la : HeightOneSpectrum (𝓞 c.F)) {T : CDVR} {io : c.F →+* T.Fr} {e : ℕ}
    (ho : OverLa la T.V io e) (y : IntFr Xo c T io) (hy : y.IsAlg) (t : ℝ) (ht : IsPhiAt Xo c la T io y t)
    (f : Rul Xo c) :
    (pjSys Xo c).val (show PtU Xo c la from PtV.mk la ho y hy t ht) f = nval T.V e (evI y f) := by sorry
