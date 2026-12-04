-- Prove2me | Theorems.hex_87.hex_cb.Thm_GlobalTheory_KJInf_evalAt_lft
-- name    : GlobalTheory.KJInf.evalAt_lft
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:40:29.424644+00:00
-- url     : https://prove2.me/theorems/87cbdc9b-5bb4-5a37-9bbd-919ce92afab3
-- title:
--   KJInf: eval At lft
-- statement:
--   The KJInf construction uses the eval At lft property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/EvalAtOneExtremalMul.lean#L56-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/EvalAtOneExtremalMul.lean#L56-L66

import Mathlib
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker
open GlobalTheory GlobalTheory.KJInf
variable {ι : Type} [Fintype ι] {a b : ℕ}
omit [Fintype ι]

theorem GlobalTheory.KJInf.evalAt_lft (g y : ι → Matrix (Fin a) (Fin a) ℂ) (F : PY ι a) :
    evalAt y (lft g F) = evalAt (fun τ => g τ * y τ) F := by sorry
