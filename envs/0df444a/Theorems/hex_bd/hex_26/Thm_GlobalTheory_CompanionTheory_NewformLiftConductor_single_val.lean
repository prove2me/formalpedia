-- Prove2me | Theorems.hex_bd.hex_26.Thm_GlobalTheory_CompanionTheory_NewformLiftConductor_single_val
-- name    : GlobalTheory.CompanionTheory.NewformLiftConductor.single_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:28.063183+00:00
-- url     : https://prove2.me/theorems/bd2675d2-6788-52a3-956f-e285def07114
-- title:
--   Newform Lift Conductor: single val
-- statement:
--   The Newform Lift Conductor construction uses the single val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftConductor.lean#L66-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftConductor.lean#L66-L78

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ba.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftConductor
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_0a.hex_c8.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle_of_ne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle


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
open IdeleGroup (finiteUnitsSingle finiteComponent ofFinite prodEquiv diagonal finiteComponent_finiteUnitsSingle finiteComponent_finiteUnitsSingle_of_ne ofFinite_finiteUnitsSingle)

theorem GlobalTheory.CompanionTheory.NewformLiftConductor.single_val {N : ℕ} {χ : DirichletCharacter ℂ N} {ω : HeckeCharacter ℚ} (h : Om N χ ω)
    (v : Pl) (u : (Qv v)ˣ) (hu : ord (u : Qv v) = 0) (n : ℤ)
    (hv : pOf v ∣ N → ((N : Qv v))⁻¹ * ((u : Qv v) - n) ∈ 𝒪[Qv v])
    (hw : ∀ w, w ≠ v → pOf w ∣ N → ((N : Qv w))⁻¹ * (1 - n) ∈ 𝒪[Qv w]) :
    ((localChar ω v u : ℂˣ) : ℂ) * χ (n : ZMod N) = 1 := by sorry
