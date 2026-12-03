-- Prove2me | Theorems.hex_67.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_Pub_NefRRModel_nefRR_dimZero
-- name    : GlobalTheory.CompanionTheory.Ar.Pub.NefRRModel.nefRR_dimZero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T23:59:11.334576+00:00
-- url     : https://prove2.me/theorems/673fe369-9c13-5dd1-8654-52d88f760767
-- title:
--   Nef RRModel: nef RR dim Zero
-- statement:
--   The Nef RRModel construction uses the nef RR dim Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/Geometry₂/ProjLineLimit.lean#L93-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/Geometry₂/ProjLineLimit.lean#L93-L116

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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]

theorem GlobalTheory.CompanionTheory.Ar.Pub.NefRRModel.nefRR_dimZero (y : (Σ k, ι k) → Ω) (a : K → ℤ) (hP : IsArithVar (mCoordIdeal y) (0 + 1))
    (hb : Birational y) :
    (∀ τ, FiniteDimensional ℚ (Submodule.span ℚ (chartLatNm y a τ : Set Ω))) ∧
      Tendsto (fun τ : ℕ => ((0 : ℕ).factorial : ℝ) *
        (Module.finrank ℚ (Submodule.span ℚ (chartLatNm y a τ : Set Ω)) : ℝ) /
        (τ : ℝ) ^ 0) atTop (𝓝 (genDeg (mCoordIdeal y) 0 a : ℝ)) := by sorry
