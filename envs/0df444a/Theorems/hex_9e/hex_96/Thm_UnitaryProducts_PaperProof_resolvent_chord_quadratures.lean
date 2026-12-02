-- Prove2me | Theorems.hex_9e.hex_96.Thm_UnitaryProducts_PaperProof_resolvent_chord_quadratures
-- name    : UnitaryProducts.PaperProof.resolvent_chord_quadratures
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:25.9452+00:00
-- url     : https://prove2.me/theorems/9e965249-697d-5078-92e3-65509ac7c028
-- title:
--   Paper Proof: resolvent chord quadratures
-- statement:
--   Lemma A.2's quadratures, proved by the displayed substitution, antiderivatives,
--   and odd cancellation in that order. This replaces the direct-`u` proof.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L238-L253
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L238-L253

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.resolvent_chord_quadratures {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    (∫ u : ℝ in (0 : ℝ)..1,
      ((Real.sqrt (1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2))))⁻¹) ^ 2) =
        walkLogSlope w ∧
    (∫ u : ℝ in (0 : ℝ)..1, (2 * u) *
      ((Real.sqrt (1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2))))⁻¹) ^ 3) =
        (Real.cos (w / 4))⁻¹ ^ 2 := by sorry
