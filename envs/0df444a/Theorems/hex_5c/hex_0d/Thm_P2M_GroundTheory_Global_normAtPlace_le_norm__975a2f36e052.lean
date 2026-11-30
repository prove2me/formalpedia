-- Prove2me | Theorems.hex_5c.hex_0d.Thm_P2M_GroundTheory_Global_normAtPlace_le_norm__975a2f36e052
-- name    : P2M_GroundTheory_Global_normAtPlace_le_norm__975a2f36e052
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:14:47.171888+00:00
-- url     : https://prove2.me/theorems/5c0d3efd-1f9f-4a1a-9aee-94ae0fd37413
-- title:
--   P2 M Ground Theory Global norm At Place le norm  975a2f36e052: P2 M Ground Theory Global norm At Place le norm  975a2f36e052
-- statement:
--   The P2 M Ground Theory Global norm At Place le norm  975a2f36e052 construction uses the P2 M Ground Theory Global norm At Place le norm  975a2f36e052 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateThetaDecay.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateThetaDecay.lean#L55-L57

import Mathlib
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup

theorem P2M_GroundTheory_Global_normAtPlace_le_norm__975a2f36e052 (v : InfinitePlace K) (z : mixedSpace K) : normAtPlace v z ≤ ‖z‖ := by sorry

alias «GroundTheory».«Global».«normAtPlace_le_norm'» := P2M_GroundTheory_Global_normAtPlace_le_norm__975a2f36e052
