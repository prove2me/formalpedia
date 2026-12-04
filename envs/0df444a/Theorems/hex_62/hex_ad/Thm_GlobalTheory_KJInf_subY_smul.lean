-- Prove2me | Theorems.hex_62.hex_ad.Thm_GlobalTheory_KJInf_subY_smul
-- name    : GlobalTheory.KJInf.subY_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:10:00.471302+00:00
-- url     : https://prove2.me/theorems/62ad5139-be35-5c91-b9d1-68b82c9c6b71
-- title:
--   KJInf: sub Y smul
-- statement:
--   The KJInf construction uses the sub Y smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockSubstitutionIdentities.lean#L70-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockSubstitutionIdentities.lean#L70-L77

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

theorem GlobalTheory.KJInf.subY_smul (hab : a ≤ b) (t : ι → ℂ) (y' : ι → Matrix (Fin b) (Fin b) ℂ) :
    subY hab (fun τ => t τ • y' τ) = (scaleFP t).comp (subY hab y') := by sorry
