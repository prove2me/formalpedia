-- Prove2me | Theorems.hex_d3.hex_db.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_extEv_nonneg_07126423359a
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_extEv_nonneg_07126423359a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:48:00.29114+00:00
-- url     : https://prove2.me/theorems/d3db5899-d218-504f-85d8-49b674b0c815
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Extension Proof ext Ev nonneg 07126423359a: P2 M Ground Theory Heights  Heights Effective HS Extension Proof ext Ev nonneg 07126423359a
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Extension Proof ext Ev nonneg 07126423359a construction uses the P2 M Ground Theory Heights  Heights Effective HS Extension Proof ext Ev nonneg 07126423359a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L137-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L137-L140

import Mathlib
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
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
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
variable {D : ℕ} {U : Type} [TopologicalSpace U]
variable {X : EmbDatum D}

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_extEv_nonneg_07126423359a (Z : ZeroDatum X) (k : Fin X.A.n) (y : X.U) : 0 ≤ extEv Z k y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«ExtensionProof».«extEv_nonneg» := P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_extEv_nonneg_07126423359a
