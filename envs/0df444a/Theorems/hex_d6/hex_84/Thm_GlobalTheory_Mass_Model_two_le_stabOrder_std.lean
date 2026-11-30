-- Prove2me | Theorems.hex_d6.hex_84.Thm_GlobalTheory_Mass_Model_two_le_stabOrder_std
-- name    : GlobalTheory.Mass.Model.two_le_stabOrder_std
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:50:59.697452+00:00
-- url     : https://prove2.me/theorems/d684b9ac-2132-5ad0-8df5-983e7ddac3ac
-- title:
--   Model: two le stab Order std
-- statement:
--   The Model construction uses the two le stab Order std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassBotBotOfInfinite.lean#L211-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassBotBotOfInfinite.lean#L211-L252

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_c2.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassBotBotOfInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Model
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E}

theorem GlobalTheory.Mass.Model.two_le_stabOrder_std (hσ : IsCMExt F E σ) (hJ : IsHermND σ J) (hd : IsTotDef σ J) (hM : 0 < M)
    (c : ClassSet (ratIn (Af F) σ J) (stdLevel σ J)) : 2 ≤ stabOrder _ _ c := by sorry
