-- Prove2me | Theorems.hex_79.hex_ba.Thm_GlobalTheory_CompanionTheory_LiftCusp_valued_natCast_lt_one_of_mem
-- name    : GlobalTheory.CompanionTheory.LiftCusp.valued_natCast_lt_one_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:13:01.209821+00:00
-- url     : https://prove2.me/theorems/79ba2001-2316-58f2-a3df-86f568a8dfb5
-- title:
--   Lift Cusp: valued nat Cast lt one of mem
-- statement:
--   The Lift Cusp construction uses the valued nat Cast lt one of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L180-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L180-L187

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

theorem GlobalTheory.CompanionTheory.LiftCusp.valued_natCast_lt_one_of_mem {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (n : ℕ)
    (hn : (n : 𝓞 K) ∈ v.asIdeal) : Valued.v ((n : ℕ) : v.adicCompletion K) < 1 := by sorry
