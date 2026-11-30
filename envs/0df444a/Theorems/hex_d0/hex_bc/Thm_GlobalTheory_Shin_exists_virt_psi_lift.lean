-- Prove2me | Theorems.hex_d0.hex_bc.Thm_GlobalTheory_Shin_exists_virt_psi_lift
-- name    : GlobalTheory.Shin.exists_virt_psi_lift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:56:43.154453+00:00
-- url     : https://prove2.me/theorems/d0bc87a0-9834-52b7-a112-9f9df2c51bb0
-- title:
--   Shin: exists virt psi lift
-- statement:
--   The Shin construction uses the exists virt psi lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterShintaniPsiLift.lean#L22-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterShintaniPsiLift.lean#L22-L85

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_68.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharpolyMemVirtualCharactersGLStatement
import Definitions.hex_5e.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorInductionVirtualCharacterPrimeStatement
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_ba.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFunctionCharpolyGLHarishChandraRecursioStatement
import Definitions.hex_7a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EveryElementIsNorm
import Definitions.hex_64.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVirtualCharacterTwistedHarishChandraInductStatement
import Definitions.hex_28.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftHarishChandraInductionEqTwistedStatement
import Definitions.hex_91.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftCharpolyRootPowerSumEqNormStatement
import Definitions.hex_1e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVirtualCharacterShintaniPsiLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin

theorem GlobalTheory.Shin.exists_virt_psi_lift : ∀ (F F' : Type) [Field F] [Field F'] [Algebra F F'] [Finite F'] (s : F' ≃ₐ[F] F'), (Module.finrank F F').Prime → s ≠ 1 → ∀ (ι : AlgebraicClosure F →ₐ[F] AlgebraicClosure F') (θ : AlgebraicClosure F' →* ℂ), (∀ x y : AlgebraicClosure F', x ≠ 0 → y ≠ 0 → θ x = θ y → x = y) → ∀ k n : ℕ, ∃ X ∈ Virt ℂ ℂ (GHat F F' n), (∀ g, X (inl g) = psiG (fun P => ∏ t : F' ≃ₐ[F] F', rootSum θ k (P.map (t : F' →+* F'))) n g) ∧ ∀ δ, X (inl δ * inr s) = shLift s (psiG (rootSum (pullθ ι θ) k) n) δ := by sorry
