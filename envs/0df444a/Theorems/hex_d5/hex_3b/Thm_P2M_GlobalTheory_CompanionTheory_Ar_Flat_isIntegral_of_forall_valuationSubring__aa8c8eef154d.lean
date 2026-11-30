-- Prove2me | Theorems.hex_d5.hex_3b.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_isIntegral_of_forall_valuationSubring__aa8c8eef154d
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_isIntegral_of_forall_valuationSubring__aa8c8eef154d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:25:54.696336+00:00
-- url     : https://prove2.me/theorems/d53b1d3b-1f16-5796-a14f-b2df2645ba49
-- title:
--   P2 M Global Theory Companion Theory Ar Flat is Integral of forall valuation Subring  aa8c8eef154d: P2 M Global Theory Companion Theory Ar Flat is Integral of forall valuation Subring  aa8c8eef154d
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat is Integral of forall valuation Subring  aa8c8eef154d construction uses the P2 M Global Theory Companion Theory Ar Flat is Integral of forall valuation Subring  aa8c8eef154d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RegularEverywhereIsIntegral.lean#L38-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RegularEverywhereIsIntegral.lean#L38-L59

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_72.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationCentreRegularUnitStatement
import Definitions.hex_db.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularEverywhereIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_isIntegral_of_forall_valuationSubring__aa8c8eef154d {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω]
    (hf : Function.Injective (algebraMap R Ω)) (a : Ω)
    (H : ∀ V : ValuationSubring Ω, (∀ r : R, algebraMap R Ω r ∈ V) → a ∈ V) : IsIntegral R a := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«isIntegral_of_forall_valuationSubring'» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_isIntegral_of_forall_valuationSubring__aa8c8eef154d
