-- Prove2me | Theorems.hex_4b.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_BaseZ_Sheet_finite_ringHom
-- name    : GlobalTheory.CompanionTheory.Ar.BaseZ.Sheet.finite_ringHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:43:57.869484+00:00
-- url     : https://prove2.me/theorems/4b7d5986-8f84-5e7f-8548-d547a2ae0f29
-- title:
--   Sheet: finite ring Hom
-- statement:
--   The Sheet construction uses the finite ring Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SheetIsOpenEmbeddingRange.lean#L19-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SheetIsOpenEmbeddingRange.lean#L19-L41

import Mathlib
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_ef.hex_66.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ArFormExists_466313de419d7e41
import Definitions.hex_f6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CodimOneIntegralSubschemeDim
import Definitions.hex_c8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleProductOfEach
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_84.hex_66.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_SheetUnsheet
import Definitions.hex_7c.hex_21.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Divisibility__PairingExists_c8dcba93bf06cf78
import Definitions.hex_4d.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SheetIsOpenEmbeddingRange
import Theorems.hex_62.hex_72.Thm_GlobalTheory_SemiAbTorsion_finite_ringHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Points GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjSpace GlobalTheory.CompanionTheory.Ar.BaseZ GlobalTheory.CompanionTheory.Ar.BGS
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BaseZ GlobalTheory.CompanionTheory.Ar.BaseZ.Sheet

theorem GlobalTheory.CompanionTheory.Ar.BaseZ.Sheet.finite_ringHom (k : Type) [CommRing k] [Module.Finite ℤ k] : Finite (k →+* ℂ) := by sorry
