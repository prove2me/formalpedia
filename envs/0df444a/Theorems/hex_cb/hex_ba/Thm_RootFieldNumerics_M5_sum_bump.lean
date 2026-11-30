-- Prove2me | Theorems.hex_cb.hex_ba.Thm_RootFieldNumerics_M5_sum_bump
-- name    : RootFieldNumerics.M5.sum_bump
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:11:54.705934+00:00
-- url     : https://prove2.me/theorems/cbba8f08-3c02-5c5f-b4b9-5761c9e4a207
-- title:
--   M5: sum bump
-- statement:
--   The M5 construction uses the sum bump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/CoeffShift.lean#L154-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/CoeffShift.lean#L154-L160

import Definitions.hex_66.hex_2b.Def_Development_WeilBound_CoreStatements_FlagImmersions_AltCMul
import Definitions.hex_e9.hex_09.Def_Development_WeilBound_CoreStatements_FlagImmersions_CoeffShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics RootFieldNumerics.M5
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

theorem RootFieldNumerics.M5.sum_bump (τ : Ψ) (c : Fin N) (k : ℕ) : ∑ τ' : Ψ, ∑ c' : Fin N, bump τ c k τ' c' = dimFl Ψ N + k := by sorry
