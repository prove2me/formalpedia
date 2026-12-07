-- Prove2me | Theorems.hex_7c.hex_95.Thm_GlobalTheory_CompanionTheory_RankinSelberg_vecMul_weyl_inv
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.vecMul_weyl_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:44.455452+00:00
-- url     : https://prove2.me/theorems/7c95a36c-6061-5c45-a6b0-cf98cd0bc8e0
-- title:
--   Rankin Selberg: vec Mul weyl inv
-- statement:
--   The Rankin Selberg construction uses the vec Mul weyl inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegralAbsoluteConvergence.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegralAbsoluteConvergence.lean#L20-L24

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_b0.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegralAbsoluteConvergence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Filter Topology
open GroundTheory.Global GroundTheory.Automorphic
open GroundTheory.Automorphic.Adele2
open Ad3 Ad3.R
open scoped NumberField.AdeleRing
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg

theorem GlobalTheory.CompanionTheory.RankinSelberg.vecMul_weyl_inv {R : Type*} [CommRing R] (r : Fin 2 → R) :
    r ᵥ* (((w0 : GL (Fin 2) R)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = ![r 1, -r 0] := by sorry
