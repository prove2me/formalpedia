-- Prove2me | Theorems.hex_9b.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_secM_mul_14e246561169
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_secM_mul_14e246561169
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:01:19.913625+00:00
-- url     : https://prove2.me/theorems/9bea6d04-eeb8-55be-8ab4-ba5525650b8c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese sec M mul 14e246561169: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese sec M mul 14e246561169
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese sec M mul 14e246561169 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese sec M mul 14e246561169 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockVeronese.lean#L106-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockVeronese.lean#L106-L114

import Mathlib
import Definitions.hex_5e.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockVeronese
import Definitions.hex_6d.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockVeronese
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_secM_mul_14e246561169 {N : ℕ} {z : (Σ k, addIdx ι N k) → Ω} {n n' : ℕ} {s t : Ω}
    (hs : s ∈ secM z (blockDeg (none : Option K) n)) (ht : t ∈ secM z (blockDeg (none : Option K) n')) :
    s * t ∈ secM z (blockDeg (none : Option K) (n + n')) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockVeronese».«secM_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_secM_mul_14e246561169
