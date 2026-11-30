-- Prove2me | Theorems.hex_66.hex_72.Thm_GlobalTheory_ChainStepCoef_om_smul
-- name    : GlobalTheory.ChainStepCoef.om_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:52:01.532404+00:00
-- url     : https://prove2.me/theorems/6672c449-5e71-5bab-910a-df7fe910e360
-- title:
--   Chain Step Coef: om smul
-- statement:
--   The Chain Step Coef construction uses the om smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilRepChainStepMatrixCoefficientTwisted.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilRepChainStepMatrixCoefficientTwisted.lean#L28-L34

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_fd.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IpOmOm
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_7f.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumEigenvectorTwoBlockParahoricStatement
import Definitions.hex_e6.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIntegralGLOfInParahoricDatumSupportMulBlockDiStatement
import Definitions.hex_6d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumTorusIntegrandEqIndicatorStatement
import Definitions.hex_69.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasureParahoricDatumSupportStatement
import Definitions.hex_5e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepChainStepMatrixCoefficientTwisted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
noncomputable section
open GlobalTheory GlobalTheory.ChainStepCoef

theorem GlobalTheory.ChainStepCoef.om_smul {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (μ : kˣ →* ℂˣ) (g : GL a k)
    (h : GL b k) (c : ℂ) (Φ : Matrix b a k → ℂ) :
    om μ g h (fun x => c * Φ x) = fun x => c * om μ g h Φ x := by sorry
