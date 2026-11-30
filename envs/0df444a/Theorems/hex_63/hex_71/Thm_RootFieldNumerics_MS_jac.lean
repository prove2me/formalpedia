-- Prove2me | Theorems.hex_63.hex_71.Thm_RootFieldNumerics_MS_jac
-- name    : RootFieldNumerics.MS.jac
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:15:37.242611+00:00
-- url     : https://prove2.me/theorems/637106b5-27e1-5233-a9be-bab40864cef5
-- title:
--   MS: jac
-- statement:
--   The MS construction uses the jac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/NormDetEq.lean#L12-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/NormDetEq.lean#L12-L28

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_96.hex_56.Def_Development_WeilBound_CoreStatements_FlagImmersions_NormDetEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
open RootFieldNumerics.MS

theorem RootFieldNumerics.MS.jac {α β n : Type} [Fintype α] [Fintype β] [Fintype n] [DecidableEq α] [DecidableEq β] [DecidableEq n]
    (C : Matrix n n ℂ) (hC : IsUnit C.det) (e : α ⊕ β ≃ n) :
    C.det * (C⁻¹.submatrix (fun b => e (.inr b)) fun b => e (.inr b)).det =
      (C.submatrix (fun a => e (.inl a)) fun a => e (.inl a)).det := by sorry
