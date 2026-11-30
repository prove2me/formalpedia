-- Prove2me | Theorems.hex_da.hex_7c.Thm_PositivityTheory_KB_WhittakerCocycle_nr_mul
-- name    : PositivityTheory.KB.WhittakerCocycle.nr_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:03:43.590038+00:00
-- url     : https://prove2.me/theorems/da7c42ae-d2b4-5fb0-99f9-cfcdc908a585
-- title:
--   Whittaker Cocycle: nr mul
-- statement:
--   The Whittaker Cocycle construction uses the nr mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/WhittakerSmoothForms/AltSmulRightComp.lean#L46-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/WhittakerSmoothForms/AltSmulRightComp.lean#L46-L58

import Definitions.hex_33.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_PSmooth
import Definitions.hex_40.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_AltSmulRightComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.WhittakerCocycle
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Γ : Type} [Group Γ]

theorem PositivityTheory.KB.WhittakerCocycle.nr_mul {U : Set V} {A : Γ →* (V →L[ℝ] V)} {φ : V → ℝ} {O : Set Γ}
    (hOv : ∀ γ, ∀ h : U, h ∈ closure {x : U | φ x ≠ 0} → ∀ hm : A γ⁻¹ h ∈ U,
      (⟨A γ⁻¹ h, hm⟩ : U) ∈ closure {x : U | φ x ≠ 0} → γ ∈ O)
    {h : V} {γ γ' : Γ} (h1 : Nr U A φ h γ) (h2 : Nr U A φ h γ') : γ⁻¹ * γ' ∈ O := by sorry
