-- Prove2me | Theorems.hex_7f.hex_26.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_sum_block_eq_weight_43f4b711d1fc
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_sum_block_eq_weight_43f4b711d1fc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:21:18.006838+00:00
-- url     : https://prove2.me/theorems/7f264b0d-5795-5b54-a3e1-92756e964dc6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Fibre Homog sum block eq weight 43f4b711d1fc: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Fibre Homog sum block eq weight 43f4b711d1fc
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Fibre Homog sum block eq weight 43f4b711d1fc construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Fibre Homog sum block eq weight 43f4b711d1fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenFibreHomog.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenFibreHomog.lean#L15-L18

import Mathlib
import Definitions.hex_ed.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenFibreHomog
import Definitions.hex_16.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenFibreHomog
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenFibreHomog
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_sum_block_eq_weight_43f4b711d1fc (m : (Σ k, ι k) →₀ ℕ) (k : K) :
    ∑ i, m ⟨k, i⟩ = Finsupp.weight (NumbersDVR.blockWeight ι) m k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenFibreHomog».«sum_block_eq_weight» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_sum_block_eq_weight_43f4b711d1fc
