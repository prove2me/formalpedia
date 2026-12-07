-- Prove2me | Theorems.hex_77.hex_6a.Thm_GlobalTheory_CompanionTheory_RankinHecke_inv_mul_mem_iff
-- name    : GlobalTheory.CompanionTheory.RankinHecke.inv_mul_mem_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:01.429274+00:00
-- url     : https://prove2.me/theorems/776addf6-f434-5efa-bfba-c6c688ecd7c6
-- title:
--   Rankin Hecke: inv mul mem iff
-- statement:
--   The Rankin Hecke construction uses the inv mul mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftHeckeEigenvalues.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftHeckeEigenvalues.lean#L18-L22

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_31.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftHeckeEigenvalues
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinHecke
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.RankinHecke.inv_mul_mem_iff {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (ϖ : Fˣ) (h1 : ord (ϖ : F) = 1) {y : F} (hy : y ≠ 0) : ((ϖ⁻¹ : Fˣ) : F) * y ∈ 𝒪[F] ↔ 1 ≤ ord y := by sorry
