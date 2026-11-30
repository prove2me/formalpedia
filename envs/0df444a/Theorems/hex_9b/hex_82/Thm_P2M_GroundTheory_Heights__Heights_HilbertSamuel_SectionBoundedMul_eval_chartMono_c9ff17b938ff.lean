-- Prove2me | Theorems.hex_9b.hex_82.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_eval_chartMono_c9ff17b938ff
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_eval_chartMono_c9ff17b938ff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:11:45.286369+00:00
-- url     : https://prove2.me/theorems/9b82b0ec-1966-538a-90bf-10c01d11fbc9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul eval chart Mono c9ff17b938ff: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul eval chart Mono c9ff17b938ff
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul eval chart Mono c9ff17b938ff construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul eval chart Mono c9ff17b938ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBoundedMul.lean#L84-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBoundedMul.lean#L84-L86

import Mathlib
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
import Definitions.hex_91.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBoundedMul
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBoundedMul
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_eval_chartMono_c9ff17b938ff (z : (Σ k, ι k) → ℂ) (c : ∀ k, ι k) (d : K → ℕ) :
    eval z (map (Int.castRingHom ℂ) (chartMono c d)) = ∏ k, z ⟨k, c k⟩ ^ d k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionBoundedMul».«eval_chartMono» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_eval_chartMono_c9ff17b938ff
