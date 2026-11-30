-- Prove2me | Theorems.hex_9c.hex_64.Thm_RootFieldNumerics_Lin_totL_apply
-- name    : RootFieldNumerics.Lin.totL_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:24:44.267538+00:00
-- url     : https://prove2.me/theorems/9c645a0c-77eb-413a-b195-bd07e1f05823
-- title:
--   Lin: tot L apply
-- statement:
--   The Lin construction uses the tot L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/DegLApply.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/DegLApply.lean#L32-L35

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_FlagImmersions_DegLApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open RootFieldNumerics RootFieldNumerics.Lin
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

theorem RootFieldNumerics.Lin.totL_apply (τ : Ψ) (F : RP Ψ N) : totL τ F = Tot τ F := by sorry
