-- Prove2me | Theorems.hex_72.hex_28.Thm_P2M_GlobalTheory_RamStepZero_sOp_ramAt_other__20a57624dd84
-- name    : P2M_GlobalTheory_RamStepZero_sOp_ramAt_other__20a57624dd84
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:43:33.230482+00:00
-- url     : https://prove2.me/theorems/72286457-74c8-52fd-a676-0e3a19d0cc0c
-- title:
--   P2 M Global Theory Ram Step Zero s Op ram At other  20a57624dd84: P2 M Global Theory Ram Step Zero s Op ram At other  20a57624dd84
-- statement:
--   The P2 M Global Theory Ram Step Zero s Op ram At other  20a57624dd84 construction uses the P2 M Global Theory Ram Step Zero s Op ram At other  20a57624dd84 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevelPrimeOperatorsStepZeroScaleNorms.lean#L117-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevelPrimeOperatorsStepZeroScaleNorms.lean#L117-L156

import Mathlib
import Definitions.hex_ad.hex_57.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TailRd
import Definitions.hex_97.hex_73.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PairForm
import Definitions.hex_72.hex_50.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnitRatio
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_35.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeterssonStepZeroScalarFormsEqPosMulInnerStatement
import Definitions.hex_9c.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelPrimeOperatorsStepZeroScaleNorms
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum MeasureTheory NumberField IsDedekindDomain Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl GlobalTheory.SeeSaw ValuativeRel IsLocalRing
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RamStepZero
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {p p' : SplitPt D k} {S : HSp D} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

theorem P2M_GlobalTheory_RamStepZero_sOp_ramAt_other__20a57624dd84 (β : Frame p S n) (β' : Frame p' S n') (P : Pair k n) (P' : Pair k n') (q : Unif k)
    (χ : AddChar 𝓀[k] ℂ) (ε : 𝓀[k]ˣ) (φ₀ : GA D S → ℂ) (hv : p.v ≠ p'.v) (h : RamAt β' P' φ₀) :
    RamAt β' P' (sOp β P q χ ε φ₀) := by sorry

alias «GlobalTheory».«RamStepZero».«sOp_ramAt_other'» := P2M_GlobalTheory_RamStepZero_sOp_ramAt_other__20a57624dd84
