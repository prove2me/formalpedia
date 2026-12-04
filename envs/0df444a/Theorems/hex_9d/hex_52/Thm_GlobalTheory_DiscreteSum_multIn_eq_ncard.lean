-- Prove2me | Theorems.hex_9d.hex_52.Thm_GlobalTheory_DiscreteSum_multIn_eq_ncard
-- name    : GlobalTheory.DiscreteSum.multIn_eq_ncard
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:22:50.728557+00:00
-- url     : https://prove2.me/theorems/9d5233ad-0fa1-572c-8c5d-89e3adf63347
-- title:
--   Discrete Sum: mult In eq ncard
-- statement:
--   The Discrete Sum construction uses the mult In eq ncard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsCompactOperatorOfIsHilbertSchmidt.lean#L194-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsCompactOperatorOfIsHilbertSchmidt.lean#L194-L226

import Mathlib
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_InnerEqZeroOfNotUEquiv
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult Filter ContinuousLinearMap Module.End
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.DiscreteSum
variable {G K H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ρ : G →* (K →L[ℂ] K)} {π : G →* (H →L[ℂ] H)} {W : Submodule ℂ K}

theorem GlobalTheory.DiscreteSum.multIn_eq_ncard (hρ : IsUnitaryRep ρ) (hπ : IsIrrUnitary π) (hm : multIn π ρ ⊤ < Cardinal.aleph0) {ι : Type}
    {W : ι → Submodule ℂ K} (hW : ∀ i, IsIrredSubrep ρ (W i))
    (hs : IsHilbertSum ℂ (fun i => W i) fun i => (W i).subtypeₗᵢ) :
    {i | IsCopy π ρ (W i)}.Finite ∧ multIn π ρ ⊤ = {i | IsCopy π ρ (W i)}.ncard := by sorry
