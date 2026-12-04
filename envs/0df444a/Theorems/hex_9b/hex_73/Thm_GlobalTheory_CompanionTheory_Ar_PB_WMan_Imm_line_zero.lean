-- Prove2me | Theorems.hex_9b.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Imm_line_zero
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm.line_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T03:57:42.110077+00:00
-- url     : https://prove2.me/theorems/9b73a7b2-6c97-5c11-b69a-93f5b94533eb
-- title:
--   Imm: line zero
-- statement:
--   The Imm construction uses the line zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentChartNinth.lean#L301-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentChartNinth.lean#L301-L392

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
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} {M : FlagModel y Ψ N j} {n d : ℕ}
  {Rb : AnLogRes (mCoordIdeal M.x) ⊤ n} {τ : Ψ} {a b : Fin N} {k₀ : K} {ca cb : Fin N}
  {F : FrameData ι Ψ N M.Ω M.blk} {kb : Fin Rb.A.n} {V : Set (Fin n → ℂ)}
  {bl : (Fin n → ℂ) → (Σ k, baseIdx ι M.blk k) → ℂ} {r : ((Σ k, baseIdx ι M.blk k) → ℂ) → Rb.X}
  {h : Ψ → Matrix (Fin N) (Fin N) ℂ} {ε : Fin n ⊕ LowIdx Ψ N j ⊕ Unit ≃ Fin (d + 2)}

theorem GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm.line_zero (hc : IsWCtx M Rb τ a b k₀ ca cb d F kb V bl r h) {w : Fin (d + 2) → ℂ} (hw : w ∈ wD ε V)
    (p : (o : Option K) → ι (o.getD k₀)) (hp : ∀ o, wPhi M F bl h ε k₀ τ ca cb w ⟨o, p o⟩ ≠ 0)
    {D : (Fin (d + 2) → ℂ) →L[ℂ] (Σ o : Option K, ι (o.getD k₀)) → ℂ}
    (hD : HasFDerivAt (fun w' => affCoord p (wPhi M F bl h ε k₀ τ ca cb w')) D w)
    {v : Fin (d + 2) → ℂ} (hv : D v = 0) (hb0 : wB ε v = 0) : v = 0 := by sorry
