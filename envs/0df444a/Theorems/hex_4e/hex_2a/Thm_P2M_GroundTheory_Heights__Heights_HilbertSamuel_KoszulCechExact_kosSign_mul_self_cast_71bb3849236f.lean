-- Prove2me | Theorems.hex_4e.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_kosSign_mul_self_cast_71bb3849236f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_kosSign_mul_self_cast_71bb3849236f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:10:11.374255+00:00
-- url     : https://prove2.me/theorems/4e2aad0d-e545-512f-96d5-722768d5d588
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact kos Sign mul self cast 71bb3849236f: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact kos Sign mul self cast 71
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact kos Sign mul self cast 71bb3849236f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact kos Sign mul self cast 71bb3849236f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L37-L38

import Mathlib
import Definitions.hex_bd.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCechExact
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_29.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechExact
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry KoszulCech
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechExact
variable {L : Type*} [CommRing L] {R : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_kosSign_mul_self_cast_71bb3849236f (A : Finset (Fin R)) (x : Fin R) : (kosSign A x : L) * kosSign A x = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechExact».«kosSign_mul_self_cast» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_kosSign_mul_self_cast_71bb3849236f
