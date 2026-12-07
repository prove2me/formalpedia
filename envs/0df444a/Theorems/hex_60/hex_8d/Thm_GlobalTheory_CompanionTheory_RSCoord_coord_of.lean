-- Prove2me | Theorems.hex_60.hex_8d.Thm_GlobalTheory_CompanionTheory_RSCoord_coord_of
-- name    : GlobalTheory.CompanionTheory.RSCoord.coord_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:09.757583+00:00
-- url     : https://prove2.me/theorems/608d8694-7177-5db4-bcff-bf56394275a8
-- title:
--   RSCoord: coord of
-- statement:
--   The RSCoord construction uses the coord of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingBottomRowOrbits.lean#L292-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingBottomRowOrbits.lean#L292-L297

import Mathlib
import Definitions.hex_de.hex_cc.Def_GroundTheory_AutomorphicForms_HaarSK
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_15.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingBottomRowOrbits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact adelicBorel)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSCoord
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.RSCoord.coord_of (μ : Measure G2) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (mK : Measure KA) [mK.IsHaarMeasure]
    [IsProbabilityMeasure mK] : ∃ C, Coord μ mK C := by sorry
