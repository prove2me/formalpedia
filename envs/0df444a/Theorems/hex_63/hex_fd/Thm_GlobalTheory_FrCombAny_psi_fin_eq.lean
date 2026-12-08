-- Prove2me | Theorems.hex_63.hex_fd.Thm_GlobalTheory_FrCombAny_psi_fin_eq
-- name    : GlobalTheory.FrCombAny.psi_fin_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T00:51:36.958328+00:00
-- url     : https://prove2.me/theorems/63fd548e-697f-5375-865c-06d4b7829cbe
-- title:
--   Fr Comb Any: psi fin eq
-- statement:
--   The Fr Comb Any construction uses the psi fin eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsJointlySmoothBiThetaTwoVarCombination.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsJointlySmoothBiThetaTwoVarCombination.lean#L22-L27

import Mathlib
import Definitions.hex_ed.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiThetaOfVac
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_95.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsJointlySmoothBiThetaTwoVarCombination
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FrCombAny
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}

theorem GlobalTheory.FrCombAny.psi_fin_eq {S T : HSp D} {w : WO S T} (hw : w.map (infPart D) = 0) (x : WO S T) :
    ψ (symplOH S T w x) = ψ (symplOH S T w ((1 - GlobalTheory.FinTranslate.eInf D) • x)) := by sorry
