-- Prove2me | Theorems.hex_7f.hex_de.Thm_GlobalTheory_SliceTarget_dagger_resS_symm
-- name    : GlobalTheory.SliceTarget.dagger_resS_symm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T04:25:49.478612+00:00
-- url     : https://prove2.me/theorems/7fdeb36e-a7d2-5701-96b4-0fabeef40a24
-- title:
--   Slice Target: dagger res S symm
-- statement:
--   The Slice Target construction uses the dagger res S symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilOperatorTargetSummandPreservesThetaFunctions.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilOperatorTargetSummandPreservesThetaFunctions.lean#L32-L34

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_53.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConjugateAdjointDagger
import Definitions.hex_9e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilOperatorOneVariableKeepsThetaFunctionsStatement
import Definitions.hex_da.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianAdjointSymplecticActionThetaHeisenbergStatement
import Definitions.hex_b4.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjWeilDatumViaAdjointExchangedPairStatement
import Definitions.hex_21.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilOperatorTargetSummandPreservesThetaFunctions
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger (dagger dagger_dagger conjAdjoint)
open GlobalTheory GlobalTheory.SliceTarget
variable {D : D7} {T A B : HSp D}

theorem GlobalTheory.SliceTarget.dagger_resS_symm (o : OrthDec T A B) (S : HSp D) (u : WO A S) (v : WO B S) :
    dagger T S ((o.resS S).symm (u, v)) = (o.resT S).symm (dagger A S u, dagger B S v) := by sorry
