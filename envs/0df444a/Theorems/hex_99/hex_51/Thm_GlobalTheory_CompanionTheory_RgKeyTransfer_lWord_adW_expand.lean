-- Prove2me | Theorems.hex_99.hex_51.Thm_GlobalTheory_CompanionTheory_RgKeyTransfer_lWord_adW_expand
-- name    : GlobalTheory.CompanionTheory.RgKeyTransfer.lWord_adW_expand
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:58:49.501616+00:00
-- url     : https://prove2.me/theorems/99518a2f-c514-5599-819c-0dd17cdc20f8
-- title:
--   Rg Key Transfer: l Word ad W expand
-- statement:
--   The Rg Key Transfer construction uses the l Word ad W expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransferStatement.lean#L133-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransferStatement.lean#L133-L145

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_b5.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_Transfer
import Definitions.hex_a1.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransferStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix Topology
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgKeyTransfer
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.Lap.LemK PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgKeyTransfer.lWord_adW_expand {ε : Fin n → Bool} (μ : Fin n → ℤ) (k : KG ε) {l : ℕ} (w : Fin l → Fin n × Fin n)
    {y : Matrix (Fin n) (Fin n) ℂ} (hy : y ∈ OmegaSet n) :
    lWord (adW ε k (((List.ofFn w).map fun p => Matrix.single p.1 p.2 (1 : ℂ)).map Neg.neg)) (PhiM μ) y =
      ∑ w' : Fin l → Fin n × Fin n, (∏ i, adC (toMK k⁻¹) (w i) (w' i)) * lw (List.ofFn w') (PhiO μ) y := by sorry
