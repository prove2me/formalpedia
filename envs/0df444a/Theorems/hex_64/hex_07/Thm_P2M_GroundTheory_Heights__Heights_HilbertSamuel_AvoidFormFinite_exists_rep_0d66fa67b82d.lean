-- Prove2me | Theorems.hex_64.hex_07.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_exists_rep_0d66fa67b82d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_exists_rep_0d66fa67b82d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:17:18.662293+00:00
-- url     : https://prove2.me/theorems/640759aa-f06f-54bd-9d82-19b5987f09f9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite exists rep 0d66fa67b82d: P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite exists rep 0d66fa67b82d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite exists rep 0d66fa67b82d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite exists rep 0d66fa67b82d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L429-L452
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L429-L452

import Mathlib
import Definitions.hex_60.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAvoidFormFinite
import Definitions.hex_aa.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreRepresentatives
import Definitions.hex_ce.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAvoidFormFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_exists_rep_0d66fa67b82d {S : Set (MRingOver ℂ ι)} {G : MRingOver ℂ ι} {e : K → ℕ}
    (hS : ∀ s ∈ S, ∃ a, IsMultiHomog s a) (hG : IsMultiHomog G e) (he : ∀ k, 1 ≤ e k)
    (hcone : ∀ z : (Σ k, ι k) → ℂ, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → (∀ s ∈ S, eval z s = 0) → eval z G ≠ 0) :
    ∃ N₀ : ℕ, ∀ (M : ℕ) (F : MRingOver ℂ ι), IsMultiHomog F (M • e) →
      ∃ d : Mon (ι := ι) (N₀ • e) → ℂ, ∀ z : (Σ k, ι k) → ℂ, (∀ s ∈ S, eval z s = 0) → eval z G ≠ 0 →
        eval z F / eval z G ^ M = ∑ ν, d ν * phi G e N₀ z ν := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AvoidFormFinite».«exists_rep» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_exists_rep_0d66fa67b82d
