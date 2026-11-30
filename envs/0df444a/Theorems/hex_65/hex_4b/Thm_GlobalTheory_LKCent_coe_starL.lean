-- Prove2me | Theorems.hex_65.hex_4b.Thm_GlobalTheory_LKCent_coe_starL
-- name    : GlobalTheory.LKCent.coe_starL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:06:02.953133+00:00
-- url     : https://prove2.me/theorems/654ba5e6-4bc8-5f18-8e06-fb63f143d7b4
-- title:
--   LKCent: coe star L
-- statement:
--   The LKCent construction uses the coe star L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjoinRootEquivMk.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjoinRootEquivMk.lean#L67-L70

import Mathlib
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSub
import Definitions.hex_77.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootEquivMk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LKCent
variable (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] {B : Type} [Ring B] [StarRing B]
  [Algebra F B] [Algebra k B] [IsScalarTower k F B] (γ : B)

theorem GlobalTheory.LKCent.coe_starL (hk : ∀ t : k, star (algebraMap k B t) = algebraMap k B t)
    (hs : ∀ x ∈ Algebra.adjoin F ({γ} : Set B), star x ∈ Algebra.adjoin F ({γ} : Set B))
    (x : Algebra.adjoin F ({γ} : Set B)) : ((starL k γ hk hs x : Algebra.adjoin F ({γ} : Set B)) : B) =
      star (x : B) := by sorry

attribute [defeq] GlobalTheory.LKCent.coe_starL
