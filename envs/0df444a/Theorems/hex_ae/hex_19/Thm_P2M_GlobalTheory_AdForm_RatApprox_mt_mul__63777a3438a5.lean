-- Prove2me | Theorems.hex_ae.hex_19.Thm_P2M_GlobalTheory_AdForm_RatApprox_mt_mul__63777a3438a5
-- name    : P2M_GlobalTheory_AdForm_RatApprox_mt_mul__63777a3438a5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:07:54.917877+00:00
-- url     : https://prove2.me/theorems/ae19e2e1-1759-59cc-a55a-1c22ae331e61
-- title:
--   P2 M Global Theory Ad Form Rat Approx mt mul  63777a3438a5: P2 M Global Theory Ad Form Rat Approx mt mul  63777a3438a5
-- statement:
--   The P2 M Global Theory Ad Form Rat Approx mt mul  63777a3438a5 construction uses the P2 M Global Theory Ad Form Rat Approx mt mul  63777a3438a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsTwistRationalLevelElementsSameCharacters.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsTwistRationalLevelElementsSameCharacters.lean#L21-L23

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevChiEqOne
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_cf.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemIffOfCarries
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_03.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTrivialCharLevelEltRationalAtTwistPrimesStatement
import Definitions.hex_bf.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartLevelExistsAdelicLevelTrivialRealLiftStatement
import Definitions.hex_58.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeCharacterEqAtDetRootsOfCongruentStatement
import Definitions.hex_84.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HalfMatrixMoveDeepCongruenceBoundStatement
import Definitions.hex_a5.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTwistRationalLevelElementsSameCharacters
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c8.hex_46.Thm_P2M_GlobalTheory_AdForm_CongAtIdem_mt_mul__19ac891fb619

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
open GlobalTheory.SeeSaw GlobalTheory.Unf
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.RatApprox

theorem P2M_GlobalTheory_AdForm_RatApprox_mt_mul__63777a3438a5 {D : D7} (V : HSp D) (g h : GA D V) :
    Formalism.L2.Theta.mt V (g * h) = Formalism.L2.Theta.mt V g * Formalism.L2.Theta.mt V h := by sorry

alias «GlobalTheory».«AdForm».«RatApprox».«mt_mul'» := P2M_GlobalTheory_AdForm_RatApprox_mt_mul__63777a3438a5
