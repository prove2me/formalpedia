-- Prove2me | Theorems.hex_67.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_le_sixteen_mul_shareExp_8a77a979aa2c
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_le_sixteen_mul_shareExp_8a77a979aa2c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:53:42.384011+00:00
-- url     : https://prove2.me/theorems/67f16d1a-649e-5b71-9fe3-265d768e1ae5
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS le sixteen mul share Exp 8a77a979aa2c: P2 M Ground Theory Heights  Heights Effective HS le sixteen mul share Exp 8a77a979aa2c
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS le sixteen mul share Exp 8a77a979aa2c construction uses the P2 M Ground Theory Heights  Heights Effective HS le sixteen mul share Exp 8a77a979aa2c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShare.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShare.lean#L20-L21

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_le_sixteen_mul_shareExp_8a77a979aa2c (e : ℕ) : e ≤ 16 * shareExp e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«le_sixteen_mul_shareExp» := P2M_GroundTheory_Heights__Heights_EffectiveHS_le_sixteen_mul_shareExp_8a77a979aa2c
