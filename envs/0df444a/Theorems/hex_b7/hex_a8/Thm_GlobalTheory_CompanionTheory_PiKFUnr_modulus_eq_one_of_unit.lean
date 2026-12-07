-- Prove2me | Theorems.hex_b7.hex_a8.Thm_GlobalTheory_CompanionTheory_PiKFUnr_modulus_eq_one_of_unit
-- name    : GlobalTheory.CompanionTheory.PiKFUnr.modulus_eq_one_of_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:12:21.657281+00:00
-- url     : https://prove2.me/theorems/b7a85400-a876-5a76-ac2b-7fb90f9cf199
-- title:
--   Pi KFUnr: modulus eq one of unit
-- statement:
--   The Pi KFUnr construction uses the modulus eq one of unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FieldInducedMaxCompactVector.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FieldInducedMaxCompactVector.lean#L30-L36

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_39.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldInducedMaxCompactVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PiKFUnr

theorem GlobalTheory.CompanionTheory.PiKFUnr.modulus_eq_one_of_unit {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (u : Kˣ) (h1 : (u : K) ∈ 𝒪[K]) (h2 : ((u⁻¹ : Kˣ) : K) ∈ 𝒪[K]) :
    modulus (u : K) = 1 := by sorry
