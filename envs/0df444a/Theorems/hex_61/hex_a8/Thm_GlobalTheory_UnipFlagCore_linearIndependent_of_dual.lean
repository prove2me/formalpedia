-- Prove2me | Theorems.hex_61.hex_a8.Thm_GlobalTheory_UnipFlagCore_linearIndependent_of_dual
-- name    : GlobalTheory.UnipFlagCore.linearIndependent_of_dual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:13:47.573507+00:00
-- url     : https://prove2.me/theorems/61a8a737-7d9e-53e0-a33c-282a01cf5466
-- title:
--   Unip Flag Core: linear Independent of dual
-- statement:
--   The Unip Flag Core construction uses the linear Independent of dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CocompactOfMemIffAdelic.lean#L784-L791
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CocompactOfMemIffAdelic.lean#L784-L791

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CocompactOfMemIffAdelic
import Theorems.hex_7b.hex_fa.Thm_GlobalTheory_AutFunCompare_inclA_injective
import Theorems.hex_f9.hex_59.Thm_GlobalTheory_AutFunCompare_tens_cocompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.UnipFlagCore
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.AutFunCompare (tens_cocompact inclA_injective)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
variable (hσ : ∀ x, σ (σ x) = x) (hJ : IsHermND σ J)
include hσ hJ
omit hσ hJ

theorem GlobalTheory.UnipFlagCore.linearIndependent_of_dual {r : ℕ} (e f : Fin r → Fin n → E) (h : ∀ a b, hE σ J (f a) (e b) = if a = b then 1 else 0) :
    LinearIndependent E e := by sorry
