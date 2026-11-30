-- Prove2me | Theorems.hex_90.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedOne_isMultiHomog_mul_979e17803800
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedOne_isMultiHomog_mul_979e17803800
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:24:18.936355+00:00
-- url     : https://prove2.me/theorems/903b0c4b-e064-5864-81a9-7aec54d332b7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated One is Multi Homog mul 979e17803800: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated One is Multi Homog mul 979e17803800
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated One is Multi Homog mul 979e17803800 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated One is Multi Homog mul 979e17803800 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedOne.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedOne.lean#L17-L22

import Mathlib
import Definitions.hex_57.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedOne
import Definitions.hex_97.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedOne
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedOne
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedOne_isMultiHomog_mul_979e17803800 {f g : MRingOver S ι} {a b : K → ℕ} (hf : IsMultiHomog f a)
    (hg : IsMultiHomog g b) : IsMultiHomog (f * g) (a + b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedOne».«isMultiHomog_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedOne_isMultiHomog_mul_979e17803800
