-- Prove2me | Theorems.hex_6c.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_GrassHeightEAux_log_block_e4c20542f8b1
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_GrassHeightEAux_log_block_e4c20542f8b1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T23:00:54.557678+00:00
-- url     : https://prove2.me/theorems/6c2b5342-49aa-5a2c-b1cc-c6f7efa35899
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Grass Height EAux log block e4c20542f8b1: P2 M Ground Theory Heights  Heights Lower Bound Free Grass Height EAux log block e4c20542f8b1
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Grass Height EAux log block e4c20542f8b1 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Grass Height EAux log block e4c20542f8b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PGrassHeightE.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PGrassHeightE.lean#L15-L34

import Mathlib
import Definitions.hex_ca.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsGrassHeightE
import Definitions.hex_30.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_Assembly
import Definitions.hex_df.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PRootHeightNE
import Definitions.hex_e5.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PGrassHeightE
import Theorems.hex_35.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_RootLogNormBoundAlt_log_block_d4d21477d1a4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights MvPolynomial Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.LowerBoundFree.GrassHeightEAux

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_GrassHeightEAux_log_block_e4c20542f8b1 (j m : ℕ) (e : ℝ) (he : UnitDetBound m j e) (Z : Matrix (Fin j) (Fin m) ℂ)
    (hZ : ∀ a b, ‖Z a b‖ = 1) (a : ℂ) (ha : a ≠ 0) (v : PlIdx j m → ℂ)
    (hv : ∀ I, v I = a * (colsOf (onePipe Z) I).det) :
    -e ≤ Real.log (‖a‖ / ‖WithLp.toLp 2 v‖) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«GrassHeightEAux».«log_block» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_GrassHeightEAux_log_block_e4c20542f8b1
