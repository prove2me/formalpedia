-- Prove2me | Theorems.hex_9c.hex_50.Thm_GlobalTheory_CompanionTheory_NewformLiftConductor_conductor_eq
-- name    : GlobalTheory.CompanionTheory.NewformLiftConductor.conductor_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:52.902485+00:00
-- url     : https://prove2.me/theorems/9c506438-886c-5e2a-911a-ef7234f3c47e
-- title:
--   Newform Lift Conductor: conductor eq
-- statement:
--   The Newform Lift Conductor construction uses the conductor eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftConductor.lean#L240-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftConductor.lean#L240-L365

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ba.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftConductor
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftConductor
open Ad3 Ad3.R
open IdeleGroup (finiteUnitsSingle finiteComponent ofFinite prodEquiv diagonal)
variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {ω : HeckeCharacter ℚ}

theorem GlobalTheory.CompanionTheory.NewformLiftConductor.conductor_eq (h : Om N χ ω) (hχ : χ.IsPrimitive)
    (hord : ∀ (v : Pl) (n : ℕ), n ≠ 0 → ord ((n : ℕ) : Qv v) = n.factorization (pOf v))
    (hpr : ∀ v, (pOf v).Prime) (hinj : Function.Injective pOf) (v : Pl) (hv : pOf v ∣ N) :
    quasiCharConductor (localChar ω v) = N.factorization (pOf v) := by sorry
