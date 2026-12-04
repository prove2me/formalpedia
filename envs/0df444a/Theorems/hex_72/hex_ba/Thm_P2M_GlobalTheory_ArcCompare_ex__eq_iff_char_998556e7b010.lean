-- Prove2me | Theorems.hex_72.hex_ba.Thm_P2M_GlobalTheory_ArcCompare_ex__eq_iff_char_998556e7b010
-- name    : P2M_GlobalTheory_ArcCompare_ex__eq_iff_char_998556e7b010
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:02:13.024424+00:00
-- url     : https://prove2.me/theorems/72ba8d1f-331b-5c19-b9d5-770ccb7e6b34
-- title:
--   P2 M Global Theory Arc Compare ex  eq iff char 998556e7b010: P2 M Global Theory Arc Compare ex  eq iff char 998556e7b010
-- statement:
--   The P2 M Global Theory Arc Compare ex  eq iff char 998556e7b010 construction uses the P2 M Global Theory Arc Compare ex  eq iff char 998556e7b010 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HolomorphicArcAgreesAnalyticDictionary.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HolomorphicArcAgreesAnalyticDictionary.lean#L20-L36

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_a8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSubspaceIsometric
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_15.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FamilyUniformisationFibreTheta
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicArcAgreesAnalyticDictionary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcCompare
variable {O : Type} [CommRing O] [StarRing O] [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
  {D₀ : Out.DegPre ℂ} [Module O D₀.X] {oa : D₀.OAct O} (d : GtDict D₀ oa)

theorem P2M_GlobalTheory_ArcCompare_ex__eq_iff_char_998556e7b010 (l l' : d.A.X →+ ℂ) (z : Fin d.A.gB → ℂ) :
    d.ex₀ (l, z) = d.ex₀ (l', z) ↔ ∀ x, eTwoPi (l x) = eTwoPi (l' x) := by sorry

alias «GlobalTheory».«ArcCompare».«ex₀_eq_iff_char» := P2M_GlobalTheory_ArcCompare_ex__eq_iff_char_998556e7b010
