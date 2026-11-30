-- Prove2me | Theorems.hex_98.hex_fb.Thm_P2M_LevelTowerAlt_MuBd_submatrix_gram__d816a857a757
-- name    : P2M_LevelTowerAlt_MuBd_submatrix_gram__d816a857a757
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:05:05.546248+00:00
-- url     : https://prove2.me/theorems/98fb747d-8d97-5622-b40f-71b1bf745efa
-- title:
--   P2 M Level Tower Alt Mu Bd submatrix gram  d816a857a757: P2 M Level Tower Alt Mu Bd submatrix gram  d816a857a757
-- statement:
--   The P2 M Level Tower Alt Mu Bd submatrix gram  d816a857a757 construction uses the P2 M Level Tower Alt Mu Bd submatrix gram  d816a857a757 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/SubmatrixGram.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/SubmatrixGram.lean#L56-L59

import Mathlib
import Definitions.hex_6e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PGramDetSandwich
import Definitions.hex_15.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LoewnerDetBound
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_f3.hex_ff.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SubmatrixGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Asymptotics
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.NineStatements
open scoped ComplexOrder
open LevelTowerAlt LevelTowerAlt.MuBd

theorem P2M_LevelTowerAlt_MuBd_submatrix_gram__d816a857a757 {N k : ℕ} (A H : Matrix (Fin N) (Fin N) ℂ) (e : Fin k → Fin N) :
    (Aᴴ * H * A).submatrix e e = (A.submatrix id e)ᴴ * H * A.submatrix id e := by sorry

alias «LevelTowerAlt».«MuBd».«submatrix_gram'» := P2M_LevelTowerAlt_MuBd_submatrix_gram__d816a857a757
