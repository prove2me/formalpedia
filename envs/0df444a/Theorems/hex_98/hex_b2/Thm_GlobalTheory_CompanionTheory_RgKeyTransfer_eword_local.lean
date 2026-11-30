-- Prove2me | Theorems.hex_98.hex_b2.Thm_GlobalTheory_CompanionTheory_RgKeyTransfer_eword_local
-- name    : GlobalTheory.CompanionTheory.RgKeyTransfer.eword_local
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:58:43.738278+00:00
-- url     : https://prove2.me/theorems/98b291da-4ad3-533c-806a-70ad590641d3
-- title:
--   Rg Key Transfer: eword local
-- statement:
--   The Rg Key Transfer construction uses the eword local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransferStatement.lean#L188-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransferStatement.lean#L188-L199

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
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}

theorem GlobalTheory.CompanionTheory.RgKeyTransfer.eword_local (ε : Fin n → Bool) {F f : Matrix (Fin n) (Fin n) ℂ → ℂ}
    {U W : Set (Matrix (Fin n) (Fin n) ℂ)} {m : Matrix (Fin n) (Fin n) ℂ} (hU : IsOpen U) (hW : IsOpen W)
    (hdiff : ∀ D, DifferentiableOn ℂ (lWord D F) U) (hWU : ∀ g ∈ W, g⁻¹ * m ∈ U)
    (hf : ∀ g ∈ W, inUJ ε g → f g = F (g⁻¹ * m)) (L : List (Fin n × Fin n)) :
    ∀ g ∈ W, inUJ ε g → Formalism.REAL.Eword ε L f g =
      lWord ((L.map fun p => Matrix.single p.1 p.2 (1 : ℂ)).map Neg.neg) F (g⁻¹ * m) := by sorry
