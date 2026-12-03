-- Prove2me | Theorems.hex_8e.hex_40.Thm_PositivityTheory_Xgp_c_sqsys_log_A
-- name    : PositivityTheory.Xgp.c_sqsys.log_A
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T03:55:32.799191+00:00
-- url     : https://prove2.me/theorems/8e40a6de-fb7d-5bdf-9c4b-9abf2fced64d
-- title:
--   c sqsys: log A
-- statement:
--   The c sqsys construction uses the log A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/LognormOrbit.lean#L175-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/LognormOrbit.lean#L175-L189

import Mathlib
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJEqSubmatrix
import Definitions.hex_49.hex_95.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_BlockFnFieldCompLe
import Definitions.hex_0d.hex_90.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsOpenHoloPreimage
import Definitions.hex_d4.hex_51.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LognormOrbit
import Theorems.hex_e7.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovGraph GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg PositivityTheory.Xgp.c_algsq
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_sqsys
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}

theorem PositivityTheory.Xgp.c_sqsys.log_A (M : FlagModel y Ψ N j) {F : FrameData ι Ψ N M.Ω M.blk} {z : (Σ k, ι k) → ℂ}
    (hz : basePart M.blk z ∈ mcPts (mCoordIdeal M.x)) (hG : M.GoodAt F (mCoordIdeal (basePart M.blk z)))
    (τ : Ψ) (a i : Fin N) {h : Matrix (Fin N) (Fin N) ℂ} (hh : IsBlockDiag j h) (hd : h.det ≠ 0) :
    (if IsProperStep N j i then 1 else valAt M.x (F.υ (τ, i)) (basePart M.blk z) * mfac j a i h) ≠ 0 ∧
    Real.log ‖(if IsProperStep N j i then 1 else valAt M.x (F.υ (τ, i)) (basePart M.blk z) * mfac j a i h)‖ =
      M.upsLog F (τ, i) z + if IsProperStep N j i then 0 else Real.log ‖mfac j a i h‖ := by sorry
