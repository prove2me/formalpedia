-- Prove2me | Theorems.hex_c2.hex_90.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_sum_single_apply_2b91bff2420e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_sum_single_apply_2b91bff2420e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:17:45.554056+00:00
-- url     : https://prove2.me/theorems/c290f899-7dbd-5542-8bf3-e0c57f0868a6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero sum single apply 2b91bff2420e: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero sum single apply 2b91
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero sum single apply 2b91bff2420e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero sum single apply 2b91bff2420e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsNonzero.lean#L46-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsNonzero.lean#L46-L56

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
omit [Fintype K]
open Classical

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_sum_single_apply_2b91bff2420e (k' : K) (j : ι k') (b : ℕ) (k : K) :
    ∑ i, (Finsupp.single (⟨k', j⟩ : Σ k, ι k) b) ⟨k, i⟩ = if k' = k then b else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallSectionsNonzero».«sum_single_apply» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_sum_single_apply_2b91bff2420e
