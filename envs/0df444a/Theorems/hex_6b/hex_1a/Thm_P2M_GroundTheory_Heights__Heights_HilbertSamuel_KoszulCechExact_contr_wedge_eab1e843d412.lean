-- Prove2me | Theorems.hex_6b.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_contr_wedge_eab1e843d412
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_contr_wedge_eab1e843d412
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:10:10.83088+00:00
-- url     : https://prove2.me/theorems/6b1a21aa-af8a-555d-bc8b-e8dcf6d57a91
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact contr wedge eab1e843d412: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact contr wedge eab1e843d412
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact contr wedge eab1e843d412 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact contr wedge eab1e843d412 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L54-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L54-L104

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_contr_wedge_eab1e843d412 (v w : Fin R → L) (F : Finset (Fin R) → L) (J : Finset (Fin R)) :
    contr w (wedge v F) J + wedge v (contr w F) J = (∑ j, v j * w j) * F J := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechExact».«contr_wedge» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_contr_wedge_eab1e843d412
