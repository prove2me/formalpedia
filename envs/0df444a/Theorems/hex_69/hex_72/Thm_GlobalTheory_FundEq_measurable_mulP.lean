-- Prove2me | Theorems.hex_69.hex_72.Thm_GlobalTheory_FundEq_measurable_mulP
-- name    : GlobalTheory.FundEq.measurable_mulP
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:21:19.644818+00:00
-- url     : https://prove2.me/theorems/6972616c-c35e-5ae7-9731-7f85004aab9f
-- title:
--   Fund Eq: measurable mul P
-- statement:
--   The Fund Eq construction uses the measurable mul P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasureEqOfStrictFundamentalSetsPlacewise.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasureEqOfStrictFundamentalSetsPlacewise.lean#L17-L19

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_02.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOn
import Definitions.hex_d1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordOfMemXa
import Definitions.hex_e6.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianStabiliserCovolumeLe
import Definitions.hex_38.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureEqOfStrictFundamentalSetsPlacewise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise NNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FundEq
open GlobalTheory.DegVol

theorem GlobalTheory.FundEq.measurable_mulP {ι : Type} {k r : ℕ} (m : ι → Formalism.QuantumDeterminants.Mt k r) :
    Measurable (fun x : ι → Formalism.QuantumDeterminants.Mt k r => mulP m x) := by sorry
