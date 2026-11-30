-- Prove2me | Theorems.hex_74.hex_f8.Thm_GlobalTheory_MomOne_uw_elliptic_flow
-- name    : GlobalTheory.MomOne.uw_elliptic_flow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:47:12.304128+00:00
-- url     : https://prove2.me/theorems/74f8203f-1886-46ed-9380-6b3b1eb59208
-- title:
--   Mom One: uw elliptic flow
-- statement:
--   The Mom One construction uses the uw elliptic flow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L311-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L311-L379

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_76.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassPAddOfNeOfDerivNeZero
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne Filter PeriodPair
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne
open UW

theorem GlobalTheory.MomOne.uw_elliptic_flow : ∀ (q : ℕ) [Fact q.Prime] (M : Mdl q), M.Ok → Ell M.L M.u ∧ Ell M.L M.w ∧ Ell M.L M.x ∧ Ell M.L M.y ∧ M.u 0 = 0 ∧ M.w 0 = 0 ∧ deriv M.u 0 = M.c ∧ (∀ z, z ∉ M.L.lattice → AnalyticAt ℂ M.x z ∧ AnalyticAt ℂ M.y z) ∧ ∀ z₀, M.Small z₀ → AnalyticAt ℂ M.u z₀ ∧ AnalyticAt ℂ M.w z₀ ∧ ‖M.ι (M.u z₀)‖ < 1 ∧ ‖M.ι (M.w z₀)‖ < 1 ∧ (∀ᶠ z in 𝓝[≠] z₀, z ∉ M.L.lattice ∧ M.y z ≠ 0 ∧ M.x z * M.w z = M.u z ∧ M.y z * M.w z = -1) ∧ ∀ᶠ z in 𝓝 z₀, (let a₁ := M.ι.symm M.W.a₁; let a₂ := M.ι.symm M.W.a₂; let a₃ := M.ι.symm M.W.a₃; let a₄ := M.ι.symm M.W.a₄; let a₆ := M.ι.symm M.W.a₆; let u := M.u z; let w := M.w z; w = u ^ 3 + a₁ * u * w + a₂ * u ^ 2 * w + a₃ * w ^ 2 + a₄ * u * w ^ 2 + a₆ * w ^ 3 ∧ deriv M.u z = M.c * (1 - a₁ * u - a₂ * u ^ 2 - 2 * a₃ * w - 2 * a₄ * u * w - 3 * a₆ * w ^ 2) ∧ deriv M.w z = M.c * (3 * u ^ 2 + a₁ * w + 2 * a₂ * u * w + a₄ * w ^ 2)) := by sorry
