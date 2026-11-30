-- Prove2me | Theorems.hex_5d.hex_fd.Thm_GlobalTheory_KZ_CocPot_inc_mul
-- name    : GlobalTheory.KZ.CocPot.inc_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:16:56.913024+00:00
-- url     : https://prove2.me/theorems/5dfd1fcf-4973-5d83-97bd-1cc542acd1e5
-- title:
--   Coc Pot: inc mul
-- statement:
--   The Coc Pot construction uses the inc mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PotentialCocycleDehomogenisedLaws.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PotentialCocycleDehomogenisedLaws.lean#L29-L40

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DehomogeniseBinaryPolyHomogeneousEquivSlashStatement
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusBasicLaws
import Definitions.hex_ba.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PotentialCocycleDehomogenisedLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.CocPot

theorem GlobalTheory.KZ.CocPot.inc_mul {w : ℕ} {Γ : Subgroup SL(2, ℤ)} {F : ℂ → MvPolynomial (Fin 2) ℂ} (hF : F ∈ Pot ℂ w Γ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (δ : SL(2, ℤ)) :
    slP ((γ * δ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) (F (mob (ofSL (γ * δ)) Complex.I)) - F Complex.I =
      slP (δ : Matrix (Fin 2) (Fin 2) ℤ)
          (slP (γ : Matrix (Fin 2) (Fin 2) ℤ) (F (mob (ofSL γ) Complex.I)) - F Complex.I) +
        (slP (δ : Matrix (Fin 2) (Fin 2) ℤ) (F (mob (ofSL δ) Complex.I)) - F Complex.I) := by sorry
