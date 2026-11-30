-- Prove2me | Theorems.hex_88.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_FrameReg_minor_reg
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.FrameReg.minor_reg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:09:32.418124+00:00
-- url     : https://prove2.me/theorems/88ba3e42-5235-5b95-9958-0cbd029395a7
-- title:
--   Frame Reg: minor reg
-- statement:
--   The Frame Reg construction uses the minor reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FrameChangeRegularEntries.lean#L246-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FrameChangeRegularEntries.lean#L246-L254

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_ce.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeScalarFactor
import Definitions.hex_03.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeRegularEntries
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.FrameReg
open GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg.FrameChange
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ]
  {y : (Σ k, ι k) → Φ} {Ψ : Type} {N j : ℕ} (M : FlagModel y Ψ N j)
  {zb : (Σ k, baseIdx ι M.blk k) → ℂ} {F₁ F₂ : FrameData ι Ψ N M.Ω M.blk}

theorem GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.FrameReg.minor_reg (hz : zb ∈ mcPts (mCoordIdeal M.x)) (hF₁ : M.IsFrame F₁) (hF₂ : M.IsFrame F₂)
    (hG₁ : M.GoodAt F₁ (mCoordIdeal zb)) (hG₂ : M.GoodAt F₂ (mCoordIdeal zb)) (p : Ψ × Fin N) (k : K)
    (hp : M.blk p = some k) {I₀ I' : Finset (Fin N)} (hI₀ : IsStepRows N j p.2 I₀)
    (hI' : IsStepRows N j p.2 I')
    (hD : RegAt M.x (mCoordIdeal zb) (detFac j p.2 ((F₁.T p.1)⁻¹ * F₂.T p.1))⁻¹) :
    RegAt M.x (mCoordIdeal zb) (minorIJ ((F₁.T p.1)⁻¹ * F₂.T p.1) I₀ I') := by sorry
