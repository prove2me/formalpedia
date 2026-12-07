-- Prove2me | Theorems.hex_a0.hex_c0.Thm_GlobalTheory_CompanionTheory_RankinSelbergHeckeProjection_pure_conj
-- name    : GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection.pure_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:37.146222+00:00
-- url     : https://prove2.me/theorems/a0c03e9d-8db4-50ee-8003-c55e88de9dec
-- title:
--   Rankin Selberg Hecke Projection: pure conj
-- statement:
--   The Rankin Selberg Hecke Projection construction uses the pure conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeProjectionEigenform.lean#L237-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeProjectionEigenform.lean#L237-L263

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_b7.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeProjectionEigenform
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
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection

theorem GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection.pure_conj {k N : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} (hp : Pure k N χ a) {p : ℕ} (pp : p.Prime)
    (hN : ¬ p ∣ N) (hχ : ‖χ p‖ = 1) : χ p * conj (a p) = a p := by sorry
