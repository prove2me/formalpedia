-- Prove2me | Theorems.hex_96.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_eval_chartMono_b75cdaf4f9dd
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_eval_chartMono_b75cdaf4f9dd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:27:34.679963+00:00
-- url     : https://prove2.me/theorems/96aeadee-577a-5d48-b138-11db148ae665
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero eval chart Mono b75cdaf4f9dd: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero eval chart Mono b75cda
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero eval chart Mono b75cdaf4f9dd construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero eval chart Mono b75cdaf4f9dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsNonzero.lean#L84-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsNonzero.lean#L84-L86

import Mathlib
import Definitions.hex_93.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionsNonzero
import Definitions.hex_24.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsNonzero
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionsNonzero
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_eval_chartMono_b75cdaf4f9dd (z : (Σ k, ι k) → ℂ) (c : ∀ k, ι k) (d : K → ℕ) :
    eval z (map (Int.castRingHom ℂ) (chartMono c d)) = ∏ k, z ⟨k, c k⟩ ^ d k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallSectionsNonzero».«eval_chartMono» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_eval_chartMono_b75cdaf4f9dd
