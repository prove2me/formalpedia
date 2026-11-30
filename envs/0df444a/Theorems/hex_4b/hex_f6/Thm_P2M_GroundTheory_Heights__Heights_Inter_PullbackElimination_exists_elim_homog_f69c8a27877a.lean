-- Prove2me | Theorems.hex_4b.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_exists_elim_homog_f69c8a27877a
-- name    : P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_exists_elim_homog_f69c8a27877a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:32:53.430538+00:00
-- url     : https://prove2.me/theorems/4bf6fe93-dbe0-4ca2-bdc6-41507d219b60
-- title:
--   P2 M Ground Theory Heights  Heights Inter Pullback Elimination exists elim homog f69c8a27877a: P2 M Ground Theory Heights  Heights Inter Pullback Elimination exists elim homog f69c8a27877a
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Pullback Elimination exists elim homog f69c8a27877a construction uses the P2 M Ground Theory Heights  Heights Inter Pullback Elimination exists elim homog f69c8a27877a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/IsMultiHomogOfPullWeight.lean#L186-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/IsMultiHomogOfPullWeight.lean#L186-L216

import Mathlib
import Definitions.hex_34.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsFurtherRest
import Definitions.hex_73.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockRatioAlg
import Definitions.hex_6e.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PLocRingPow
import Definitions.hex_7e.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PProjBundleMultiHomogGrad
import Definitions.hex_9b.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogOfPullWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.Inter.PullbackElimination
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_exists_elim_homog_f69c8a27877a {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')} {P' : Ideal (MRing ι')} {n : ℕ}
    (hv : IsBlockMap κ v) (hP' : IsArithVar P' (n + 1)) (hQ : IsArithVar (imageZ v P') (n + 1))
    {g : MRing ι'} {d : K' → ℕ} (hg : IsMultiHomog g d) (hgP : g ∉ P')
    (c : ∀ k', ι' k') (hc : ∀ k', (X ⟨k', c k'⟩ : MRing ι') ∉ P') :
    ∃ (r : ℕ) (a : ℕ → MRing ι) (D : K' → ℕ), a 0 ∉ imageZ v P' ∧
      IsWeightedHomogeneous (pullWeight v) (a 0) D ∧
      ∑ i ∈ Finset.range (r + 1),
        rename v (a i) * (g ^ i * (∏ k', (X ⟨k', c k'⟩ : MRing ι') ^ d k') ^ (r - i)) ∈ P' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«PullbackElimination».«exists_elim_homog» := P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_exists_elim_homog_f69c8a27877a
