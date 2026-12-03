-- Prove2me | Theorems.hex_5e.hex_ac.Thm_GlobalTheory_EtC_GmStep_DegRow_etaleSpaceCohomologyPullback_degreeZeroClass
-- name    : GlobalTheory.EtC.GmStep.DegRow.etaleSpaceCohomologyPullback_degreeZeroClass
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T22:21:54.656418+00:00
-- url     : https://prove2.me/theorems/5eac0283-6566-50ba-af66-691dea23fb54
-- title:
--   Deg Row: etale Space Cohomology Pullback degree Zero Class
-- statement:
--   The Deg Row construction uses the etale Space Cohomology Pullback degree Zero Class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimplicialSpectralRowExactZeroOfAcyclic.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimplicialSpectralRowExactZeroOfAcyclic.lean#L64-L66

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_c4.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicProperties
import Definitions.hex_10.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeraySimplicialCocycleCoboundaryOfAcyclicLevels
import Definitions.hex_0d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafBasicPropertiStatement
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialSpectralRowExactZeroOfAcyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.GmStep
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GmStep GlobalTheory.EtC.GmStep.DegRow
variable {R : Type} [CommRing R] (F : Shv R)

theorem GlobalTheory.EtC.GmStep.DegRow.etaleSpaceCohomologyPullback_degreeZeroClass {P P' : PSh} (f : P ⟶ P') (s : (free R).obj P' ⟶ F) :
    pull R (disc.map f) F 0 (cls0 F P' s) = cls0 F P ((free R).map f ≫ s) := by sorry
