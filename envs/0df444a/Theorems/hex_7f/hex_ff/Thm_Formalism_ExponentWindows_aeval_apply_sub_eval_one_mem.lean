-- Prove2me | Theorems.hex_7f.hex_ff.Thm_Formalism_ExponentWindows_aeval_apply_sub_eval_one_mem
-- name    : Formalism.ExponentWindows.aeval_apply_sub_eval_one_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:15:29.191538+00:00
-- url     : https://prove2.me/theorems/7fff9284-c2d5-4152-b275-5d1d77f78abf
-- title:
--   Exponent Windows: aeval apply sub eval one mem
-- statement:
--   The Exponent Windows construction uses the aeval apply sub eval one mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/AevalApplySubEvalOneMem.lean#L21-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/AevalApplySubEvalOneMem.lean#L21-L41

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_8c.hex_b0.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_AevalApplySubEvalOneMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows

theorem Formalism.ExponentWindows.aeval_apply_sub_eval_one_mem {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (γ : Module.End R M) (U : Submodule R M) (hU : ∀ u ∈ U, γ u ∈ U) (w : M)
    (hw : γ w - w ∈ U) (P : Polynomial R) :
    Polynomial.aeval γ P w - P.eval 1 • w ∈ U := by sorry
