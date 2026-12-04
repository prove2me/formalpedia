-- Prove2me | Theorems.hex_5a.hex_f7.Thm_PositivityTheory_HtPt_Kftwo_exists_countable_algClosed
-- name    : PositivityTheory.HtPt.Kftwo.exists_countable_algClosed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:05:01.305611+00:00
-- url     : https://prove2.me/theorems/5af79c4f-4fed-5647-b317-5b4e157d8e23
-- title:
--   Kftwo: exists countable alg Closed
-- statement:
--   The Kftwo construction uses the exists countable alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoDatum.lean#L60-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoDatum.lean#L60-L73

import Mathlib
import Definitions.hex_cd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsHomFamilyOfPureTypeComplexTriple
import Definitions.hex_6f.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTateIsoOfPeriods
import Definitions.hex_ab.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PelStructureDescendsFieldExtension
import Definitions.hex_9c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyDataDescendCountableSubrings
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NonemptyRingHomComplex
import Definitions.hex_e8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsObjOfUniformisedTripleComplex
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullback
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_9f.hex_95.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem PositivityTheory.HtPt.Kftwo.exists_countable_algClosed {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Set Ω) (hs : s.Countable) :
    ∃ K₀ : Subfield Ω, s ⊆ K₀ ∧ Countable K₀ ∧ IsAlgClosed K₀ := by sorry
