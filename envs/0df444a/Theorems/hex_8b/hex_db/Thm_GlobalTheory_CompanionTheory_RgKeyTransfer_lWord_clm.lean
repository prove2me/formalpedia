-- Prove2me | Theorems.hex_8b.hex_db.Thm_GlobalTheory_CompanionTheory_RgKeyTransfer_lWord_clm
-- name    : GlobalTheory.CompanionTheory.RgKeyTransfer.lWord_clm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:58:44.481233+00:00
-- url     : https://prove2.me/theorems/8bdb46bf-198f-5885-9fad-cd35573aa9e1
-- title:
--   Rg Key Transfer: l Word clm
-- statement:
--   The Rg Key Transfer construction uses the l Word clm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransferStatement.lean#L171-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransferStatement.lean#L171-L186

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

theorem GlobalTheory.CompanionTheory.RgKeyTransfer.lWord_clm {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
    [NormedSpace ℂ E'] (ℓ : E →L[ℂ] E') {U : Set (Matrix (Fin n) (Fin n) ℂ)} (hU : IsOpen U)
    {P : Matrix (Fin n) (Fin n) ℂ → E} (hP : ∀ D, DifferentiableOn ℂ (lWord D P) U)
    (D : List (Matrix (Fin n) (Fin n) ℂ)) :
    Set.EqOn (lWord D fun y => ℓ (P y)) (fun y => ℓ (lWord D P y)) U := by sorry
