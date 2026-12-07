-- Prove2me | Theorems.hex_4e.hex_94.Thm_PositivityTheory_ThKF0_Grow_dR_sum
-- name    : PositivityTheory.ThKF0.Grow.dR_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:35:56.324041+00:00
-- url     : https://prove2.me/theorems/4e94a887-3c77-51c7-8364-80c810f4ac43
-- title:
--   Grow: d R sum
-- statement:
--   The Grow construction uses the d R sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowInt.lean#L184-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowInt.lean#L184-L200

import Definitions.hex_2c.hex_1a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ContinuousOfMem
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_cf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAdelicAddCharLocalComponentNeOne
import Definitions.hex_15.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open scoped Matrix NNReal ENNReal Classical SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}

theorem PositivityTheory.ThKF0.Grow.dR_sum (hψ : IsStd ψ) {ι : Type} [Fintype ι] (a : ι → ℝ) (b : ι → V F κ × V F κ) {Φ : (κ → AF F) → ℂ}
    (hΦ : Φ ∈ schA F κ) : dR ψ (∑ j, a j • b j) Φ = ∑ j, (a j : ℂ) • dR ψ (b j) Φ := by sorry
