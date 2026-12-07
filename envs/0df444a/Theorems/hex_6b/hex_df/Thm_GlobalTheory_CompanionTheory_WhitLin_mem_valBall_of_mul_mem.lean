-- Prove2me | Theorems.hex_6b.hex_df.Thm_GlobalTheory_CompanionTheory_WhitLin_mem_valBall_of_mul_mem
-- name    : GlobalTheory.CompanionTheory.WhitLin.mem_valBall_of_mul_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:42.216077+00:00
-- url     : https://prove2.me/theorems/6bdfff11-1bd8-5f6c-ac1b-2505c732e720
-- title:
--   Whit Lin: mem val Ball of mul mem
-- statement:
--   The Whit Lin construction uses the mem val Ball of mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerLinearity.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerLinearity.lean#L26-L32

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2 GodementSectionLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitLin
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.WhitLin.mem_valBall_of_mul_mem {h x : F} (hh : h ≠ 0) {M : ℤ} (hx : h * x ∈ valBall F M) :
    x ∈ valBall F (M - ord h) := by sorry
