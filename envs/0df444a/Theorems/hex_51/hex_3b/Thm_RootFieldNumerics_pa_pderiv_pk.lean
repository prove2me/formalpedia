-- Prove2me | Theorems.hex_51.hex_3b.Thm_RootFieldNumerics_pa_pderiv_pk
-- name    : RootFieldNumerics.pa_pderiv_pk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:59:39.338664+00:00
-- url     : https://prove2.me/theorems/513bc1ff-ff9b-4451-828e-095313cad8db
-- title:
--   Root Field Numerics: pa pderiv pk
-- statement:
--   The Root Field Numerics construction uses the pa pderiv pk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ShiftPowerSumMul.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ShiftPowerSumMul.lean#L9-L25

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_b1.hex_72.Def_Development_WeilBound_CoreStatements_FlagImmersions_FlagDegreeLinearFunctionals
import Definitions.hex_f3.hex_15.Def_Development_WeilBound_CoreStatements_FlagImmersions_DegFlPowerSumMul
import Definitions.hex_58.hex_7e.Def_Development_WeilBound_CoreStatements_FlagImmersions_ShiftPowerSumMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics

theorem RootFieldNumerics.pa_pderiv_pk {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ} (τ σ : Ψ) (i : Fin N) (k : ℕ) :
    pderiv (σ, i) (pk τ k : RP Ψ N) = if σ = τ then C (k : ℝ) * X (τ, i) ^ (k - 1) else 0 := by sorry
