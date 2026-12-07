-- Prove2me | Theorems.hex_54.hex_d8.Thm_GlobalTheory_CompanionTheory_LiftCusp_constantTerm_lift_eq_zero
-- name    : GlobalTheory.CompanionTheory.LiftCusp.constantTerm_lift_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:28.869556+00:00
-- url     : https://prove2.me/theorems/54d8afaa-a817-512f-b116-8f1be9a80bcd
-- title:
--   Lift Cusp: constant Term lift eq zero
-- statement:
--   The Lift Cusp construction uses the constant Term lift eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L407-L447
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L407-L447

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_51.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftCuspForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LiftCusp
open GroundTheory.Automorphic GroundTheory.Automorphic.GL2Classical GroundTheory.Automorphic.AutomorphicForm
open AdelicGLn GroundTheory.Global ModularForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GlobalTheory.CompanionTheory.LiftCusp.constantTerm_lift_eq_zero {k : ℕ} {χ : DirichletCharacter ℂ N}
    {f : CuspForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)} {ω : HeckeCharacter ℚ}
    {φ : AdelicGL ℚ 2 → ℂ} (hω : Ad3.R.Om N χ ω) (hL : Ad3.R.Lift k N f ω φ)
    (h : GL (Fin 2) ℝ) (w : FiniteAdelicGL ℚ 2) :
    ∫ x in fundamentalSet ℚ, φ (unipAdele x * (realEmb h * finEmb ℚ 2 w)) ∂adeleMeasure ℚ = 0 := by sorry
