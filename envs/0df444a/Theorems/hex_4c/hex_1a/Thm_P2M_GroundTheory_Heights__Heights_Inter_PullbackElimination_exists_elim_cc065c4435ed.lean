-- Prove2me | Theorems.hex_4c.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_exists_elim_cc065c4435ed
-- name    : P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_exists_elim_cc065c4435ed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:17:22.160059+00:00
-- url     : https://prove2.me/theorems/4c1a8236-786a-5f58-b711-a1dd24b8ce1a
-- title:
--   P2 M Ground Theory Heights  Heights Inter Pullback Elimination exists elim cc065c4435ed: P2 M Ground Theory Heights  Heights Inter Pullback Elimination exists elim cc065c4435ed
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Pullback Elimination exists elim cc065c4435ed construction uses the P2 M Ground Theory Heights  Heights Inter Pullback Elimination exists elim cc065c4435ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/IsMultiHomogOfPullWeight.lean#L79-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/IsMultiHomogOfPullWeight.lean#L79-L184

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

theorem P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_exists_elim_cc065c4435ed {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')} {P' : Ideal (MRing ι')} {n : ℕ}
    (hv : IsBlockMap κ v) (hP' : IsArithVar P' (n + 1)) (hQ : IsArithVar (imageZ v P') (n + 1))
    {g : MRing ι'} {d : K' → ℕ} (hg : IsMultiHomog g d) (hgP : g ∉ P')
    (c : ∀ k', ι' k') (hc : ∀ k', (X ⟨k', c k'⟩ : MRing ι') ∉ P') :
    ∃ (r : ℕ) (a : ℕ → MRing ι), a 0 ∉ imageZ v P' ∧
      ∑ i ∈ Finset.range (r + 1),
        rename v (a i) * (g ^ i * (∏ k', (X ⟨k', c k'⟩ : MRing ι') ^ d k') ^ (r - i)) ∈ P' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«PullbackElimination».«exists_elim» := P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_exists_elim_cc065c4435ed
