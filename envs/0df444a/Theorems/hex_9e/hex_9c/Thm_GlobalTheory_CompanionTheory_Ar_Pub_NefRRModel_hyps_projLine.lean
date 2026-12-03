-- Prove2me | Theorems.hex_9e.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_Pub_NefRRModel_hyps_projLine
-- name    : GlobalTheory.CompanionTheory.Ar.Pub.NefRRModel.hyps_projLine
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:59:11.094079+00:00
-- url     : https://prove2.me/theorems/9e9cf8f9-12d8-5eba-9e88-a50e54808560
-- title:
--   Nef RRModel: hyps proj Line
-- statement:
--   The Nef RRModel construction uses the hyps proj Line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/Geometry₂/ProjLineLimit.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/Geometry₂/ProjLineLimit.lean#L12-L19

import Mathlib
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_33.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsDimZero
import Definitions.hex_90.hex_1b.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__ProjLineLimit_d0f80322312d4c63
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Pub GlobalTheory.CompanionTheory.Ar.Pub.NefRRModel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel Filter Topology
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
open ProjLine

theorem GlobalTheory.CompanionTheory.Ar.Pub.NefRRModel.hyps_projLine :
    IsArithVar (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) (1 + 1) ∧ Birational (ι := GlobalTheory (Fin 2)) y ∧
      NefOnGenericDeg (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) (fun _ => 1) ∧
      genDeg (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) 1 (fun _ => 1) = 1 := by sorry
