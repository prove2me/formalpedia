-- Prove2me | Theorems.hex_c8.hex_fd.Thm_GlobalTheory_CompanionTheory_HolOm_prod_zpow_eq
-- name    : GlobalTheory.CompanionTheory.HolOm.prod_zpow_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:58:39.644156+00:00
-- url     : https://prove2.me/theorems/c8fd3215-0523-5068-887f-69b2507cf1c8
-- title:
--   Hol Om: prod zpow eq
-- statement:
--   The Hol Om construction uses the prod zpow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L181-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L181-L186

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

theorem GlobalTheory.CompanionTheory.HolOm.prod_zpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℤ) {u : ℂ} (hu : u ≠ 0) :
    ∏ i ∈ s, u ^ f i = u ^ ∑ i ∈ s, f i := by sorry
