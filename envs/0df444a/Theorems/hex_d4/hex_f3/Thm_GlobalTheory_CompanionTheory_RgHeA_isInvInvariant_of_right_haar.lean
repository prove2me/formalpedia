-- Prove2me | Theorems.hex_d4.hex_f3.Thm_GlobalTheory_CompanionTheory_RgHeA_isInvInvariant_of_right_haar
-- name    : GlobalTheory.CompanionTheory.RgHeA.isInvInvariant_of_right_haar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T19:24:17.072001+00:00
-- url     : https://prove2.me/theorems/d4f36635-c186-5666-853c-113775553d3b
-- title:
--   Rg He A: is Inv Invariant of right haar
-- statement:
--   The Rg He A construction uses the is Inv Invariant of right haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixCoefficientOrthogonalityRelation.lean#L10-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixCoefficientOrthogonalityRelation.lean#L10-L33

import Mathlib
import Definitions.hex_ee.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulInner
import Definitions.hex_97.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientOrthogonalityRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods GlobalTheory.CompanionTheory.RgHeA
open scoped InnerProductSpace ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHeA

theorem GlobalTheory.CompanionTheory.RgHeA.isInvInvariant_of_right_haar {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] : μ.IsInvInvariant := by sorry
