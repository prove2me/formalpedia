-- Prove2me | Theorems.hex_c9.hex_b1.Thm_GlobalTheory_AvgJet_evalL_apply
-- name    : GlobalTheory.AvgJet.evalL_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:35:58.958482+00:00
-- url     : https://prove2.me/theorems/c9b17c5e-d789-548c-9adb-6566deaeef8f
-- title:
--   Avg Jet: eval L apply
-- statement:
--   The Avg Jet construction uses the eval L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompactUnitaryAverageFockPolynomialJetFunctional.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompactUnitaryAverageFockPolynomialJetFunctional.lean#L21-L21

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_18.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MvZOneEqMapUnivSubst
import Definitions.hex_22.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EvalAtJetMap
import Definitions.hex_13.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryAverageFockPolynomialJetFunctional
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
open Formalism.BasicNotions Formalism.L2.DIV MeasureTheory
open scoped Matrix
noncomputable section
open MvPolynomial GlobalTheory.KJInf
open GlobalTheory GlobalTheory.AvgJet
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.AvgJet.evalL_apply {a : ℕ} (y : ι → Matrix (Fin a) (Fin a) ℂ) (F : PY ι a) : evalL y F = evalAt y F := by sorry
