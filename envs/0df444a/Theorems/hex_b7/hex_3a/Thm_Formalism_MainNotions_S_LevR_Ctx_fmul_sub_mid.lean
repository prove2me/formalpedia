-- Prove2me | Theorems.hex_b7.hex_3a.Thm_Formalism_MainNotions_S_LevR_Ctx_fmul_sub_mid
-- name    : Formalism.MainNotions.S.LevR.Ctx.fmul_sub_mid
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:39:32.020634+00:00
-- url     : https://prove2.me/theorems/b73a545e-8368-5a67-a56a-79f8bcb141df
-- title:
--   Ctx: fmul sub mid
-- statement:
--   The Ctx construction uses the fmul sub mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/WeightedMirrorLevelOperator.lean#L470-L474
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/WeightedMirrorLevelOperator.lean#L470-L474

import Definitions.hex_da.hex_f1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliarySlotStates
import Definitions.hex_93.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedMirrorLevelOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
set_option linter.unusedVariables false
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LevR
open Formalism.QuantumDeterminants
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
open Formalism.MainNotions.S.LevR.Ctx
variable {B : Base E} {r : ℕ} {C : Ctx B r} {SS : Fin B.k0 → (Fin (r + 1) → ℂ) → E →L[ℂ] E} {b : Bool}

theorem Formalism.MainNotions.S.LevR.Ctx.fmul_sub_mid {n : ℕ} (X M N Z : C.FM n) :
    C.fmul X (C.fmul M Z) - C.fmul X (C.fmul N Z) = C.fmul X (C.fmul (M - N) Z) := by sorry
