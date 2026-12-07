-- Prove2me | Theorems.hex_5e.hex_15.Thm_GlobalTheory_CompanionTheory_NewformLiftConductor_mem_unitFiltrationUnits_iff_inv_mul
-- name    : GlobalTheory.CompanionTheory.NewformLiftConductor.mem_unitFiltrationUnits_iff_inv_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:56.208667+00:00
-- url     : https://prove2.me/theorems/5e159514-7d9f-5bc4-9306-d104c2c8f1ee
-- title:
--   Newform Lift Conductor: mem unit Filtration Units iff inv mul
-- statement:
--   The Newform Lift Conductor construction uses the mem unit Filtration Units iff inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftConductor.lean#L28-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftConductor.lean#L28-L40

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
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.NewformLiftConductor.mem_unitFiltrationUnits_iff_inv_mul {j : ℕ} (hj : 1 ≤ j) {y : F} (hy : y ≠ 0)
    (hord : ord y = j) (u : Fˣ) : u ∈ unitFiltrationUnits F j ↔ y⁻¹ * ((u : F) - 1) ∈ 𝒪[F] := by sorry
