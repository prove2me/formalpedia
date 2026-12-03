-- Prove2me | Theorems.hex_5a.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_Pub_NefRRModel_genDeg_nonneg
-- name    : GlobalTheory.CompanionTheory.Ar.Pub.NefRRModel.genDeg_nonneg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T23:59:11.139616+00:00
-- url     : https://prove2.me/theorems/5a40337f-9bb8-5c77-bba4-5b3c81d0ed03
-- title:
--   Nef RRModel: gen Deg nonneg
-- statement:
--   The Nef RRModel construction uses the gen Deg nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/Geometry₂/ProjLineLimit.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/Geometry₂/ProjLineLimit.lean#L31-L35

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

theorem GlobalTheory.CompanionTheory.Ar.Pub.NefRRModel.genDeg_nonneg (h : NefRR) (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    [CharZero Ω] (y : (Σ k, ι k) → Ω) (D : ℕ) (a : K → ℤ) (h1 : IsArithVar (mCoordIdeal y) (D + 1))
    (h2 : Birational y) (h3 : NefOnGenericDeg (mCoordIdeal y) a) : 0 ≤ genDeg (mCoordIdeal y) D a := by sorry
