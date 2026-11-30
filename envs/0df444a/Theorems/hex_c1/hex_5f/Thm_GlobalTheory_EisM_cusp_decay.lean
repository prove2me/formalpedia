-- Prove2me | Theorems.hex_c1.hex_5f.Thm_GlobalTheory_EisM_cusp_decay
-- name    : GlobalTheory.EisM.cusp_decay
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:53:44.726044+00:00
-- url     : https://prove2.me/theorems/c15f07e6-5b2f-50cb-b61f-efae93f1966c
-- title:
--   Eis M: cusp decay
-- statement:
--   The Eis M construction uses the cusp decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspFormCoeffSeqExpDecayAtEveryCusp.lean#L20-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspFormCoeffSeqExpDecayAtEveryCusp.lean#L20-L54

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_fb.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCuspFormGamma1OfIsCuspFormCoeffSeqStatement
import Definitions.hex_ee.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormCoeffSeqExpDecayAtEveryCusp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory GlobalTheory.EisM
open Matrix.SpecialLinearGroup
open scoped Pointwise

theorem GlobalTheory.EisM.cusp_decay : ∀ (k L N : ℕ) (ε : DirichletCharacter ℂ N) (a : ℕ → ℂ) (γ : SL(2, ℤ)), 1 ≤ k → 0 < L → N ∣ L →
    CF k L (ch ε) a → ∃ C δ : ℝ, 0 < δ ∧ ∀ τ : ℍ, 1 / 2 ≤ τ.im →
      ‖qs a (γ • τ)‖ ^ 2 * (γ • τ).im ^ k ≤ C * Real.exp (-δ * τ.im) := by sorry
