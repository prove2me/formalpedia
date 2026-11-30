-- Prove2me | Theorems.hex_d9.hex_66.Thm_GlobalTheory_Cyc_TwistLift_lift_of_kill
-- name    : GlobalTheory.Cyc.TwistLift.lift_of_kill
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:41:38.339457+00:00
-- url     : https://prove2.me/theorems/d966a5e2-9e78-5fd7-9219-222431b44c3b
-- title:
--   Twist Lift: lift of kill
-- statement:
--   The Twist Lift construction uses the lift of kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousFixingSubgroupEquiv.lean#L108-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousFixingSubgroupEquiv.lean#L108-L167

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_e4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GalExtCContinuous
import Definitions.hex_0c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCycCycChar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_f0.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicNormZpowSubOnePadicValInt
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open ReciprocityTheory.Gal Filter Topology
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]

theorem GlobalTheory.Cyc.TwistLift.lift_of_kill (ψ : G →* ℤ_[l]ˣ) (hψ : Continuous fun g => (ψ g : ℤ_[l])) (N : ℕ)
    (H : ∀ d ∈ Z2 (charRep ψ), ∃ b : G → ℤ_[l], Continuous b ∧
      ∀ p, d1 (charRep ψ) b p = (l : ℤ_[l]) ^ N * d p) (c : G → ℚ_[l])
    (hc : ∀ σ τ, ‖c (σ * τ) - c σ - ((ψ σ : ℤ_[l]) : ℚ_[l]) * c τ‖ ≤ 1)
    (hloc : ∀ σ, ∀ᶠ τ in 𝓝 σ, ‖c τ - c σ‖ ≤ 1) :
    ∃ z : G → ℚ_[l], Continuous z ∧ (∀ σ τ, z (σ * τ) = z σ + ((ψ σ : ℤ_[l]) : ℚ_[l]) * z τ) ∧
      ∀ σ, ‖z σ - (l : ℚ_[l]) ^ N * c σ‖ ≤ 1 := by sorry
