-- Prove2me | Theorems.hex_95.hex_41.Thm_UnitaryProducts_PaperProof_rounded_duhamel_display_chain
-- name    : UnitaryProducts.PaperProof.rounded_duhamel_display_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:38:37.234155+00:00
-- url     : https://prove2.me/theorems/95419b5e-c32b-5e5c-a4ce-463fb6659ba5
-- title:
--   Paper Proof: rounded duhamel display chain
-- statement:
--   Section 4 opening: Duhamel first bounds the integral of the generator
--   norm difference. The derivative estimate bounds that integral by `h/4`;
--   the intervening rounded-clock integral is evaluated without an inequality.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CellEquations.lean#L51-L81
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CellEquations.lean#L51-L81

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_81.hex_e8.Def_UnitaryProducts_PaperProof_CellEquations
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Complex Real Set MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.rounded_duhamel_display_chain {H Hd U V : ℝ → 𝕄} {T : ℕ}
    (hT : 0 < T) {h : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ h)
    (hKr : IsRegulated (fun t ↦ H (t / T)) 0 T)
    (hGr : IsRegulated (fun t ↦ H ((⌊t + 1 / 2⌋ : ℝ) / T)) 0 T)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (hV : IsEvolution (fun t ↦ H ((⌊t + 1 / 2⌋ : ℝ) / T)) V 0 T) :
    ‖V T - U T‖ ≤ (∫ t in (0 : ℝ)..T,
      ‖H (t / T) - H ((⌊t + 1 / 2⌋ : ℝ) / T)‖) ∧
    (∫ t in (0 : ℝ)..T, ‖H (t / T) - H ((⌊t + 1 / 2⌋ : ℝ) / T)‖) ≤
      h / T * (∫ t in (0 : ℝ)..T, |t - (⌊t + 1 / 2⌋ : ℝ)|) ∧
    h / T * (∫ t in (0 : ℝ)..T, |t - (⌊t + 1 / 2⌋ : ℝ)|) = h / 4 := by sorry
