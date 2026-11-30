-- Prove2me | Theorems.hex_ce.hex_a6.Thm_Formalism_MainNotions_S_LevR_Ctx_ee_nil_eq
-- name    : Formalism.MainNotions.S.LevR.Ctx.ee_nil_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:39:25.982207+00:00
-- url     : https://prove2.me/theorems/cea6828e-2cf9-546d-a7ce-8a04905f5424
-- title:
--   Ctx: ee nil eq
-- statement:
--   The Ctx construction uses the ee nil eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/WeightedMirrorLevelOperator.lean#L479-L494
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/WeightedMirrorLevelOperator.lean#L479-L494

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

theorem Formalism.MainNotions.S.LevR.Ctx.ee_nil_eq (Y : ℂ) :
    C.ee SS [] Y = ∑ l : Fin B.k0, C.fmul (C.fdiag (fun _ ρ => (Y + (B.rhoP ρ l : ℂ))⁻¹))
      (fun s t x => if s = t then (zOf x / star (zOf x)) • SS l x else 0) := by sorry
