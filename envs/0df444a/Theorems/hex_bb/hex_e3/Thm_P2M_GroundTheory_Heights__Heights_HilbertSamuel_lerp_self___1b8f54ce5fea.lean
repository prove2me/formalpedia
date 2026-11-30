-- Prove2me | Theorems.hex_bb.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_lerp_self___1b8f54ce5fea
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_lerp_self___1b8f54ce5fea
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:27:59.032931+00:00
-- url     : https://prove2.me/theorems/bbe3ccc7-1787-548b-90a1-855f820c24ad
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel lerp self   1b8f54ce5fea: P2 M Ground Theory Heights  Heights Hilbert Samuel lerp self   1b8f54ce5fea
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel lerp self   1b8f54ce5fea construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel lerp self   1b8f54ce5fea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsBergman.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsBergman.lean#L60-L63

import Mathlib
import Definitions.hex_66.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjectiveSections
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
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
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights
  GroundTheory.Heights₂.Heights.CP
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_lerp_self___1b8f54ce5fea {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
    {L : HolLineBundle A} (W : Weight L) (t : ℝ) : (W.lerp W t).φ = W.φ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«lerp_self_φ» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_lerp_self___1b8f54ce5fea
