-- Prove2me | Theorems.hex_ad.hex_ec.Thm_GlobalTheory_Harm_pushLetters_intCast_of_isHomogeneous
-- name    : GlobalTheory.Harm.pushLetters_intCast_of_isHomogeneous
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:45:39.314121+00:00
-- url     : https://prove2.me/theorems/adec763e-601a-5ba2-9532-c7b5cc0051ab
-- title:
--   Harm: push Letters int Cast of is Homogeneous
-- statement:
--   The Harm construction uses the push Letters int Cast of is Homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PushLettersIntCastOfIsHomogeneous.lean#L273-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PushLettersIntCastOfIsHomogeneous.lean#L273-L282

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix NumberField
open ReciprocityTheory.ChartRestriction.G.FD (cc herm)
open GlobalTheory GlobalTheory.Harm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {K : Type*} [Field K]
  {T : Type*} {p q n : ℕ}
variable (τ : T → E →+* K) {c : T → Fin p → ℕ} {c' : T → Fin q → ℕ}
  {Λ Λ' : Submodule (𝓞 E) (Fin n → E)} {P : Poly K T p q (Fin n)}

theorem GlobalTheory.Harm.pushLetters_intCast_of_isHomogeneous (M : ℤ) {d : ℕ} (hP : P.IsHomogeneous d) :
    pushLetters p q τ ((M : E) • 1) P = (M : 𝓞 K) ^ d • P := by sorry
