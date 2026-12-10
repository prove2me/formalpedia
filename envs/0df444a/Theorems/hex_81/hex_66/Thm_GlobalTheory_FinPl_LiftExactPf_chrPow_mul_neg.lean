-- Prove2me | Theorems.hex_81.hex_66.Thm_GlobalTheory_FinPl_LiftExactPf_chrPow_mul_neg
-- name    : GlobalTheory.FinPl.LiftExactPf.chrPow_mul_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T06:36:47.94463+00:00
-- url     : https://prove2.me/theorems/81664e5c-67ae-581b-86bb-a5f5e4309b8f
-- title:
--   Lift Exact Pf: chr Pow mul neg
-- statement:
--   The Lift Exact Pf construction uses the chr Pow mul neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitLiftExactConstantProof.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitLiftExactConstantProof.lean#L24-L27

import Mathlib
import Definitions.hex_45.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_DoubleCollapse
import Definitions.hex_44.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamifiedThetaLiftCommutesSplitPlaceOperators
import Definitions.hex_b2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LinearModelSplitPlaceCharacterEquivarianceStatement
import Definitions.hex_01.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KernelsCommuteExplicitConstStatement
import Definitions.hex_4f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLiftExactConstantProof
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.LiftExactPf

theorem GlobalTheory.FinPl.LiftExactPf.chrPow_mul_neg {D : D7} (χ : (AE D)ˣ →* Circle) (a : (AE D)ˣ) (e : ℤ) :
    chrPow χ a e * chrPow χ a (-e) = 1 := by sorry
