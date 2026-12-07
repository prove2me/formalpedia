-- Prove2me | Theorems.hex_d0.hex_33.Thm_GlobalTheory_CompanionTheory_LiftCusp_valued_natCast_lt_one
-- name    : GlobalTheory.CompanionTheory.LiftCusp.valued_natCast_lt_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:13:00.508485+00:00
-- url     : https://prove2.me/theorems/d0330ef6-3511-59cb-b98f-b006b16e1e34
-- title:
--   Lift Cusp: valued nat Cast lt one
-- statement:
--   The Lift Cusp construction uses the valued nat Cast lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L189-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L189-L195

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

theorem GlobalTheory.CompanionTheory.LiftCusp.valued_natCast_lt_one (v : Ad3.Pl) (h : Ad3.pOf v ∣ N) :
    Valued.v ((N : ℕ) : Ad3.Qv v) < 1 := by sorry
