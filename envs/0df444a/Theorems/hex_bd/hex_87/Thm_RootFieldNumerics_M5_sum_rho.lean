-- Prove2me | Theorems.hex_bd.hex_87.Thm_RootFieldNumerics_M5_sum_rho
-- name    : RootFieldNumerics.M5.sum_rho
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:29:23.038171+00:00
-- url     : https://prove2.me/theorems/bd87e932-d0f4-52bf-8b27-fa9199001fef
-- title:
--   M5: sum rho
-- statement:
--   The M5 construction uses the sum rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/CoeffShift.lean#L145-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/CoeffShift.lean#L145-L152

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

theorem RootFieldNumerics.M5.sum_rho : ∑ τ : Ψ, ∑ c : Fin N, rho τ c = dimFl Ψ N := by sorry
