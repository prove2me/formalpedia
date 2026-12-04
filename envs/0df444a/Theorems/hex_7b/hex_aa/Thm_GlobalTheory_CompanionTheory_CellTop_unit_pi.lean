-- Prove2me | Theorems.hex_7b.hex_aa.Thm_GlobalTheory_CompanionTheory_CellTop_unit_pi
-- name    : GlobalTheory.CompanionTheory.CellTop.unit_pi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:00:27.058305+00:00
-- url     : https://prove2.me/theorems/7baa1933-5dde-5218-86e5-081131086f30
-- title:
--   Cell Top: unit pi
-- statement:
--   The Cell Top construction uses the unit pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitOfRetract.lean#L152-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitOfRetract.lean#L152-L166

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_64.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvFinSSOneNot
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_3d.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitOfRetract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellTop
open scoped Matrix Topology

theorem GlobalTheory.CompanionTheory.CellTop.unit_pi {ι : Type*} [Fintype ι] {K : ι → Type*} [∀ i, Field (K i)] [∀ i, TopologicalSpace (K i)]
    [∀ i, ContinuousInv₀ (K i)] [∀ i, T1Space (K i)] :
    IsOpen {x : ∀ i, K i | IsUnit x} ∧ ContinuousOn (Ring.inverse : (∀ i, K i) → ∀ i, K i) {x | IsUnit x} := by sorry
