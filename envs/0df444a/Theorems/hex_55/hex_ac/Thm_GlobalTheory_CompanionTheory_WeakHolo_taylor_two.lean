-- Prove2me | Theorems.hex_55.hex_ac.Thm_GlobalTheory_CompanionTheory_WeakHolo_taylor_two
-- name    : GlobalTheory.CompanionTheory.WeakHolo.taylor_two
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:29:42.799678+00:00
-- url     : https://prove2.me/theorems/55ac2fdf-3cf1-56e6-b123-b3111ac4506e
-- title:
--   Weak Holo: taylor two
-- statement:
--   The Weak Holo construction uses the taylor two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousDerivFamily.lean#L11-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousDerivFamily.lean#L11-L60

import Mathlib
import Definitions.hex_f9.hex_78.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_EisensteinGrowthForms_LocFinType
import Definitions.hex_77.hex_44.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EisCont
import Definitions.hex_d7.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousDerivFamily
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeakHolo
open Metric Set Filter Topology Complex Real

theorem GlobalTheory.CompanionTheory.WeakHolo.taylor_two {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {s₀ : ℂ} {r M : ℝ}
    (hr : 0 < r) (hb : closedBall s₀ (3 * r) ⊆ U) (hM : ∀ z ∈ closedBall s₀ (3 * r), ‖f z‖ ≤ M) {η : ℂ}
    (hη : ‖η‖ ≤ r) : ‖f (s₀ + η) - f s₀ - η * deriv f s₀‖ ≤ M / r ^ 2 * ‖η‖ ^ 2 := by sorry
