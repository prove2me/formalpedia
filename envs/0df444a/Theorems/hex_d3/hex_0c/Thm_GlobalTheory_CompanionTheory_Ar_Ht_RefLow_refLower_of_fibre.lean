-- Prove2me | Theorems.hex_d3.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_Ht_RefLow_refLower_of_fibre
-- name    : GlobalTheory.CompanionTheory.Ar.Ht.RefLow.refLower_of_fibre
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:27:17.183814+00:00
-- url     : https://prove2.me/theorems/d30c6ab8-592f-5d07-bab8-442818ad8bea
-- title:
--   Ref Low: ref Lower of fibre
-- statement:
--   The Ref Low construction uses the ref Lower of fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RefLowerOfFibreInput.lean#L203-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RefLowerOfFibreInput.lean#L203-L333

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_1a.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineHeightBoundedUnitStatement
import Definitions.hex_c4.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AmpleHeightBoundsStatement
import Definitions.hex_79.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightedFlagDegreeLowerBoundStatement
import Definitions.hex_f6.hex_40.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OrthogonalFlagDegreeComparisonStatement
import Definitions.hex_3b.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalNormOutsideFiniteSet
import Definitions.hex_6f.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FieldChange
import Definitions.hex_f0.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RefLowerOfFibreInput
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.RefLow

theorem GlobalTheory.CompanionTheory.Ar.Ht.RefLow.refLower_of_fibre (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (j k : ℕ) (R : RootModel Ψ (j + 1 + (k + 1)))
    (hA : AmpleQ R.y R.A.a) (hFl : FlatUnit R) (hFi : FibreInput R) : RefLower R := by sorry
