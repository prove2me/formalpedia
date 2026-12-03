-- Prove2me | Theorems.hex_72.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Imm_fst_deriv
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm.fst_deriv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T03:57:42.579702+00:00
-- url     : https://prove2.me/theorems/7215e6c7-e847-5a4a-8cc9-475aeb72999d
-- title:
--   Imm: fst deriv
-- statement:
--   The Imm construction uses the fst deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentChartNinth.lean#L153-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentChartNinth.lean#L153-L162

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_d2.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSecondStatement
import Definitions.hex_f1.hex_46.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartFourthStatement
import Definitions.hex_03.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartNinth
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm.fst_deriv (M : FlagModel y Ψ N j) (F : FrameData ι Ψ N M.Ω M.blk) (zb : (Σ k, baseIdx ι M.blk k) → ℂ)
    (h : Ψ → Matrix (Fin N) (Fin N) ℂ) {k₀ : K} {Z : ℂ → (Σ o : Option K, ι (o.getD k₀)) → ℂ}
    {p : (o : Option K) → ι (o.getD k₀)} (hd : HasDerivAt (fun s => affCoord p (Z s)) 0 0)
    (hc : ∀ q, ContinuousAt (fun s => Z s q) 0) (hp : ∀ o, Z 0 ⟨o, p o⟩ ≠ 0) {τ' : Ψ} (a' : Fin N) {b' : Fin N} {k : K}
    (hk : M.blk (τ', stepOf N j b') = some k)
    (h0 : twMinor M F zb (stepOf N j b') k (h τ')⁻¹ (fstPt k₀ (Z 0)) (stepCols N j (stepOf N j b')) ≠ 0) :
    HasDerivAt (fun s => lowRead M F zb h (fstPt k₀ (Z s)) τ' a' b') 0 0 := by sorry
