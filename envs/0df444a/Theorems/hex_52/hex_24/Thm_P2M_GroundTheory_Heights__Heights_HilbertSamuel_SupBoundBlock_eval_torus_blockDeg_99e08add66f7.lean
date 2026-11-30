-- Prove2me | Theorems.hex_52.hex_24.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundBlock_eval_torus_blockDeg_99e08add66f7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundBlock_eval_torus_blockDeg_99e08add66f7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:20:30.709184+00:00
-- url     : https://prove2.me/theorems/5224b225-c179-5a7a-8c3e-7b02fc1e97c0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Block eval torus block Deg 99e08add66f7: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Block eval torus block Deg 99e08add66
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Block eval torus block Deg 99e08add66f7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Block eval torus block Deg 99e08add66f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSupBoundBlock.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSupBoundBlock.lean#L18-L31

import Mathlib
import Definitions.hex_80.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundBlock
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_31.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionPullback
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_41.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSupBoundBlock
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundBlock_eval_torus_blockDeg_99e08add66f7 {f : MRing ι} {k₀ : K} {n : ℕ} (hf : IsMultiHomog f (blockDeg k₀ n))
    (c : K → ℂ) (z : (Σ k, ι k) → ℂ) :
    eval (fun p => c p.1 * z p) (map (Int.castRingHom ℂ) f) =
      c k₀ ^ n * eval z (map (Int.castRingHom ℂ) f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundBlock».«eval_torus_blockDeg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundBlock_eval_torus_blockDeg_99e08add66f7
