-- Prove2me | Theorems.hex_86.hex_96.Thm_GlobalTheory_ThetaFacCompl_exists_orth
-- name    : GlobalTheory.ThetaFacCompl.exists_orth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:29:13.630331+00:00
-- url     : https://prove2.me/theorems/8696243f-531b-5237-b36a-16864bc77cb8
-- title:
--   Theta Fac Compl: exists orth
-- statement:
--   The Theta Fac Compl construction uses the exists orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOfMemSpanImage.lean#L48-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOfMemSpanImage.lean#L48-L94

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaFacCompl
open scoped ComplexConjugate
variable {M : Type*} [AddCommGroup M] [Module ℂ M] (Z : Submodule ℂ M) (q : M → M → ℂ)

theorem GlobalTheory.ThetaFacCompl.exists_orth (hadd : ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, q (a + b) c = q a c + q b c)
    (hsmul : ∀ a ∈ Z, ∀ c ∈ Z, ∀ t : ℂ, q (t • a) c = t * q a c)
    (hherm : ∀ a ∈ Z, ∀ b ∈ Z, q b a = conj (q a b)) (hpos : ∀ a ∈ Z, q a a = 0 → a = 0) :
    ∀ S : Finset M, (↑S : Set M) ⊆ Z → ∀ x ∈ Z, ∃ n ∈ Submodule.span ℂ (S : Set M), ∀ u ∈ S, q u (x - n) = 0 := by sorry
