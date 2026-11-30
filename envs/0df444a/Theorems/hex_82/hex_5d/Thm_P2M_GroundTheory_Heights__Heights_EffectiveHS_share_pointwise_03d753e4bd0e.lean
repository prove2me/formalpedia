-- Prove2me | Theorems.hex_82.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_share_pointwise_03d753e4bd0e
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_share_pointwise_03d753e4bd0e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:53:34.431722+00:00
-- url     : https://prove2.me/theorems/825dbcd3-937a-5038-bc63-069640450b5a
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS share pointwise 03d753e4bd0e: P2 M Ground Theory Heights  Heights Effective HS share pointwise 03d753e4bd0e
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS share pointwise 03d753e4bd0e construction uses the P2 M Ground Theory Heights  Heights Effective HS share pointwise 03d753e4bd0e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShare.lean#L39-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShare.lean#L39-L90

import Mathlib
import Definitions.hex_a4.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShareBound
import Definitions.hex_73.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PShareCore
import Definitions.hex_d4.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PShare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Filter Topology
noncomputable section
variable {n : ℕ} {MS : Type} [TopologicalSpace MS]

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_share_pointwise_03d753e4bd0e {x y t ω N hF hθ hτ hW wn rh κ Cf Cθ Cτ cw CompactFixesLatticeTheory K : ℝ} {a e : ℕ}
    (hae : e ≤ 16 * a) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) (hω : 0 < ω) (hN : 0 ≤ N)
    (hF0 : 0 < hF) (hθ0 : 0 < hθ) (hτ0 : 0 < hτ) (hW0 : 0 < hW) (hκ : 0 < κ)
    (hbk : hF * hθ * hτ ^ a = κ * hW ^ e)
    (hf : x * hF ≤ Cf) (hth : y * hθ ≤ Cθ) (htau : t * hτ ≤ Cτ * Real.exp (-(4 * rh)))
    (hcw : 0 < cw) (hwn : 0 ≤ wn) (hw : cw * Real.exp (-(rh / 2)) ≤ wn ^ 2) (hK : -K ≤ rh)
    (hfl : wn ≤ CompactFixesLatticeTheory * (hW * (ω * Real.sqrt (1 + N)))) :
    x * (y * (ω ^ e)⁻¹) * t ^ a ≤
      Cf * Cθ * Cτ ^ a * Real.exp (K * (4 * a - e / 4)) * (CompactFixesLatticeTheory / Real.sqrt cw) ^ e / κ *
        (1 + N) ^ ((e : ℝ) / 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«share_pointwise» := P2M_GroundTheory_Heights__Heights_EffectiveHS_share_pointwise_03d753e4bd0e
