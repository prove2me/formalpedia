-- Prove2me | Theorems.hex_b7.hex_64.Thm_GlobalTheory_BurnsideSub_matRep_apply
-- name    : GlobalTheory.BurnsideSub.matRep_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:32:28.819056+00:00
-- url     : https://prove2.me/theorems/b764f8c8-ef28-5574-b584-89d2cd555f7b
-- title:
--   Burnside Sub: mat Rep apply
-- statement:
--   The Burnside Sub construction uses the mat Rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SpanRestrictEqTopOfAbsIrrSub.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SpanRestrictEqTopOfAbsIrrSub.lean#L8-L11

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfAbsIrreducible
import Definitions.hex_ef.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRestrictEqTopOfAbsIrrSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.BurnsideSub

theorem GlobalTheory.BurnsideSub.matRep_apply {k Γ : Type} [Field k] [Group Γ] {a : ℕ} (ρ : Γ →* GL (Fin a) k) (g : Γ)
    (v : Fin a → k) :
    matRep ((Units.coeHom _).comp ρ) g v = (ρ g : Matrix (Fin a) (Fin a) k).mulVec v := by sorry
