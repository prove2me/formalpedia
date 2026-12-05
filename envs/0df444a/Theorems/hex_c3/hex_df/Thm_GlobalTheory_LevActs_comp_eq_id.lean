-- Prove2me | Theorems.hex_c3.hex_df.Thm_GlobalTheory_LevActs_comp_eq_id
-- name    : GlobalTheory.LevActs.comp_eq_id
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:28:21.713387+00:00
-- url     : https://prove2.me/theorems/c3dfffa6-b786-519a-9e10-9f623825e7b7
-- title:
--   Lev Acts: comp eq id
-- statement:
--   The Lev Acts construction uses the comp eq id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/LevelAutActsOnRaisedModel.lean#L219-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/LevelAutActsOnRaisedModel.lean#L219-L230

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_84.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_OpenImmersionCompStructureEqGeneric
import Definitions.hex_a5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MapToUniversalObjectUnique
import Definitions.hex_00.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimilitudeOfAutModLevelIdeal
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_7b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelAutActsOnRaisedModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.LevActs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H}

theorem GlobalTheory.LevActs.comp_eq_id (hL : Out.Laws) {l : Level H} (hA : l.A = 1) (Xo : Moduli D l) {g g' : D.La → D.La}
    {f f' : Xo.X ⟶ Xo.X} (ν : SABMap Xo.univ.t Xo.univ.t f) (ν' : SABMap Xo.univ.t Xo.univ.t f')
    (hf : f ≫ Xo.s = Xo.s) (hf' : f' ≫ Xo.s = Xo.s)
    (h : ∀ a, (Xo.univ.eta (g a)).left ≫ ν.φ = f ≫ (Xo.univ.eta a).left)
    (h' : ∀ a, (Xo.univ.eta (g' a)).left ≫ ν'.φ = f' ≫ (Xo.univ.eta a).left)
    (hg : ∀ a, D.ModN l.M (g (g' a) - a)) : f ≫ f' = 𝟙 _ := by sorry
