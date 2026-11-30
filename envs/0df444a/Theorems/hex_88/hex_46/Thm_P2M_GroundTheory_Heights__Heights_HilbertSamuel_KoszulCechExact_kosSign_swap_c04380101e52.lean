-- Prove2me | Theorems.hex_88.hex_46.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_kosSign_swap_c04380101e52
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_kosSign_swap_c04380101e52
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:09:58.042462+00:00
-- url     : https://prove2.me/theorems/884663c8-545c-5682-a73c-91ea3ee9997f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact kos Sign swap c04380101e52: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact kos Sign swap c04380101e52
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact kos Sign swap c04380101e52 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact kos Sign swap c04380101e52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L40-L48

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_kosSign_swap_c04380101e52 {J : Finset (Fin R)} {j k : Fin R} (hj : j ∉ J) (hk : k ∈ J) (hjk : j ≠ k) :
    kosSign J j * kosSign (insert j (J.erase k)) k = -(kosSign (J.erase k) k * kosSign (J.erase k) j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechExact».«kosSign_swap» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_kosSign_swap_c04380101e52
