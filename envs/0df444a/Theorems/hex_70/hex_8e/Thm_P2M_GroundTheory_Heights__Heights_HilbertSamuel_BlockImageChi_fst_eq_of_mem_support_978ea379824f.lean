-- Prove2me | Theorems.hex_70.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_fst_eq_of_mem_support_978ea379824f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_fst_eq_of_mem_support_978ea379824f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:18:25.688327+00:00
-- url     : https://prove2.me/theorems/708e779f-a016-5d5b-ab85-b77a63c60b0e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi fst eq of mem support 978ea379824f: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi fst eq of mem support 978ea379
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi fst eq of mem support 978ea379824f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi fst eq of mem support 978ea379824f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L58-L63

import Mathlib
import Definitions.hex_fb.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageChi
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
import Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
import Definitions.hex_56.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageChi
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageChi
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {r : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_fst_eq_of_mem_support_978ea379824f {f : MRing ι} {k₀ : K} {n : ℕ} (hf : IsMultiHomog f (blockDeg k₀ n))
    {c : (Σ k, ι k) →₀ ℕ} (hc : coeff c f ≠ 0) {p : Σ k, ι k} (hp : p ∈ c.support) : p.1 = k₀ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageChi».«fst_eq_of_mem_support» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_fst_eq_of_mem_support_978ea379824f
