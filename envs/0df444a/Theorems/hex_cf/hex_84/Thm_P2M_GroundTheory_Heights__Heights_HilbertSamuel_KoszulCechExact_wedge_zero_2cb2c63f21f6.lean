-- Prove2me | Theorems.hex_cf.hex_84.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_wedge_zero_2cb2c63f21f6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_wedge_zero_2cb2c63f21f6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:10:13.604036+00:00
-- url     : https://prove2.me/theorems/cf842ad9-933b-5744-9078-a843b4f14c57
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact wedge zero 2cb2c63f21f6: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact wedge zero 2cb2c63f21f6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact wedge zero 2cb2c63f21f6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact wedge zero 2cb2c63f21f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L50-L52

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_wedge_zero_2cb2c63f21f6 (v : Fin R → L) (J : Finset (Fin R)) : wedge v (fun _ => 0) J = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechExact».«wedge_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_wedge_zero_2cb2c63f21f6
