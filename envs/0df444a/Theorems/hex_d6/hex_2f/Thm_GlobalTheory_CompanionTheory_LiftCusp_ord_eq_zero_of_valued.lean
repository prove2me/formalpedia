-- Prove2me | Theorems.hex_d6.hex_2f.Thm_GlobalTheory_CompanionTheory_LiftCusp_ord_eq_zero_of_valued
-- name    : GlobalTheory.CompanionTheory.LiftCusp.ord_eq_zero_of_valued
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:13:45.846908+00:00
-- url     : https://prove2.me/theorems/d62f2301-e959-5716-aa85-3f5b8de9ade7
-- title:
--   Lift Cusp: ord eq zero of valued
-- statement:
--   The Lift Cusp construction uses the ord eq zero of valued property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L232-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L232-L239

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

theorem GlobalTheory.CompanionTheory.LiftCusp.ord_eq_zero_of_valued (v : Ad3.Pl) (x : (Ad3.Qv v)ˣ) (h : Valued.v (x : Ad3.Qv v) = 1) :
    GroundTheory.LocalField.ord (x : Ad3.Qv v) = 0 := by sorry
