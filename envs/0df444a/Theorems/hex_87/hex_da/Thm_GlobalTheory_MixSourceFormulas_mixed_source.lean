-- Prove2me | Theorems.hex_87.hex_da.Thm_GlobalTheory_MixSourceFormulas_mixed_source
-- name    : GlobalTheory.MixSourceFormulas.mixed_source
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:14:11.037986+00:00
-- url     : https://prove2.me/theorems/87dab32f-f43a-58f7-af33-c4f3d02d871a
-- title:
--   Mix Source Formulas: mixed source
-- statement:
--   The Mix Source Formulas construction uses the mixed source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MixedModelFormulasWittSourceProof.lean#L20-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MixedModelFormulasWittSourceProof.lean#L20-L43

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_66.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittSourceMixedCoordHeisenbergRestrictionStatement
import Definitions.hex_aa.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilOperatorsWittParabolicOriginToPointStatement
import Definitions.hex_7e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittMixedModelUnipotentFormulasStatement
import Definitions.hex_cf.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepresentationValueAtOriginLeviFactorStatement
import Definitions.hex_07.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinateOriginWeilRepTargetEquivariantStatement
import Definitions.hex_9e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedModelFormulasWittSourceProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.MixSourceFormulas

theorem GlobalTheory.MixSourceFormulas.mixed_source : ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule.MixedSource D := by sorry
