-- Prove2me | Theorems.hex_4d.hex_cc.Thm_GlobalTheory_GapAmp_bessel_schur_gap
-- name    : GlobalTheory.GapAmp.bessel_schur_gap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:07:36.093174+00:00
-- url     : https://prove2.me/theorems/4dcce023-5937-56bd-a2d0-3cebd6ca0246
-- title:
--   Gap Amp: bessel schur gap
-- statement:
--   The Gap Amp construction uses the bessel schur gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SchurAlongFamily.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SchurAlongFamily.lean#L26-L33

import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Mathlib
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Definitions.hex_fa.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableBcWeight
import Definitions.hex_94.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselMapMultipleIsometryLargeGapStatement
import Definitions.hex_22.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeMultOneDecayOfLargeGapHypothesesStatement
import Definitions.hex_0b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableEmbeddingLmul
import Definitions.hex_d7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SizesLargeOfPowerBounds
import Definitions.hex_fc.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SchurAlongFamily
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open GlobalTheory GlobalTheory.GapAmp
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants

theorem GlobalTheory.GapAmp.bessel_schur_gap (hH : GlobalTheory.GapIn.Hyp) (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 : ℝ)
    (hCl : 1000 ≤ Cl) : BSch D large₂ C' Cl Cg cb Cu cT CT C0 := by sorry
