-- Prove2me | Theorems.hex_c9.hex_a0.Thm_GlobalTheory_KJInf_frDet_prod_ne_zero
-- name    : GlobalTheory.KJInf.frDet_prod_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:58:46.616542+00:00
-- url     : https://prove2.me/theorems/c9a0be6d-76ba-5311-ba93-d84d3b8bb752
-- title:
--   KJInf: fr Det prod ne zero
-- statement:
--   The KJInf construction uses the fr Det prod ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockSubstitutionIdentities.lean#L113-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockSubstitutionIdentities.lean#L113-L118

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_00.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockSubstitutionIdentities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KJInf
variable {ι : Type} [Fintype ι] {a b : ℕ}

theorem GlobalTheory.KJInf.frDet_prod_ne_zero : (∏ τ, (frDet ℂ a τ : PY ι a)) ≠ 0 := by sorry
