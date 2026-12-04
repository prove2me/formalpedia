-- Prove2me | Theorems.hex_98.hex_13.Thm_GlobalTheory_CompanionTheory_CellTop_unit_prod
-- name    : GlobalTheory.CompanionTheory.CellTop.unit_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:00:03.384776+00:00
-- url     : https://prove2.me/theorems/98139551-f909-58b3-8530-62679a3fde75
-- title:
--   Cell Top: unit prod
-- statement:
--   The Cell Top construction uses the unit prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitOfRetract.lean#L168-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitOfRetract.lean#L168-L182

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

theorem GlobalTheory.CompanionTheory.CellTop.unit_prod {X Y : Type*} [CommRing X] [CommRing Y] [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsOpen {x : X | IsUnit x}) (hX' : ContinuousOn (Ring.inverse : X → X) {x | IsUnit x})
    (hY : IsOpen {x : Y | IsUnit x}) (hY' : ContinuousOn (Ring.inverse : Y → Y) {x | IsUnit x}) :
    IsOpen {x : X × Y | IsUnit x} ∧ ContinuousOn (Ring.inverse : X × Y → X × Y) {x | IsUnit x} := by sorry
