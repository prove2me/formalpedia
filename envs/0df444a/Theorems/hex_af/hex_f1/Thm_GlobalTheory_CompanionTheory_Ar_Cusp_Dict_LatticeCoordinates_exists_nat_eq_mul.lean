-- Prove2me | Theorems.hex_af.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_LatticeCoordinates_exists_nat_eq_mul
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Dict.LatticeCoordinates.exists_nat_eq_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T17:29:39.316147+00:00
-- url     : https://prove2.me/theorems/aff1ac73-1b35-5c80-9ee2-f47220cb323c
-- title:
--   Lattice Coordinates: exists nat eq mul
-- statement:
--   The Lattice Coordinates construction uses the exists nat eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LatticeRationalEmbedding.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LatticeRationalEmbedding.lean#L18-L23

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_b7.hex_47.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BlockGLSupportedMemMirabolicSupported
import Definitions.hex_69.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LatticeRationalEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cusp.Dict.LatticeCoordinates
open scoped TensorProduct nonZeroDivisors

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Dict.LatticeCoordinates.exists_nat_eq_mul {E : Type} [Field E] [NumberField E] {a : 𝓞 E} (ha : a ≠ 0) :
    ∃ (k : ℕ) (b : 𝓞 E), k ≠ 0 ∧ (k : 𝓞 E) = b * a := by sorry
