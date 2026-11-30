-- Prove2me | Theorems.hex_83.hex_ba.Thm_GlobalTheory_CompanionTheory_HolOm_PhiM_rowop
-- name    : GlobalTheory.CompanionTheory.HolOm.PhiM_rowop
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:58:46.806531+00:00
-- url     : https://prove2.me/theorems/83ba7ed4-74de-5cc1-9427-3bb47ef29c5d
-- title:
--   Hol Om: Phi M rowop
-- statement:
--   The Hol Om construction uses the Phi M rowop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L227-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L227-L229

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_bc.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicFunctionFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix ReciprocityTheory.ChartRestriction.DS.S7
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HolOm
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
open PositivityTheory.RgDs.K

theorem GlobalTheory.CompanionTheory.HolOm.PhiM_rowop (μ : Fin n → ℤ) {a b : Fin n} (hab : b < a) (s : ℂ) (z : Matrix (Fin n) (Fin n) ℂ) :
    PhiM μ (z + s • (Matrix.single a b 1 * z)) = PhiM μ z := by sorry
