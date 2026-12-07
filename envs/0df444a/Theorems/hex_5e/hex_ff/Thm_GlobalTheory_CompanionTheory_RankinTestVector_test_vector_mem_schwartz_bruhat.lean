-- Prove2me | Theorems.hex_5e.hex_ff.Thm_GlobalTheory_CompanionTheory_RankinTestVector_test_vector_mem_schwartz_bruhat
-- name    : GlobalTheory.CompanionTheory.RankinTestVector.test_vector_mem_schwartz_bruhat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:56.757552+00:00
-- url     : https://prove2.me/theorems/5effd52d-5f34-5b17-8196-c9fae312da08
-- title:
--   Rankin Test Vector: test vector mem schwartz bruhat
-- statement:
--   The Rankin Test Vector construction uses the test vector mem schwartz bruhat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOne.lean#L106-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOne.lean#L106-L121

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_0c.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinTestVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.RankinTestVector.test_vector_mem_schwartz_bruhat {μ : Fˣ →* ℂˣ} {n : ℕ} (hn : 1 ≤ n) (hk : unitFiltrationUnits F n ≤ μ.ker) :
    phi0 n μ ∈ GodementSectionLocal.schwartzBruhat2 F := by sorry
