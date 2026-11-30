-- Prove2me | Theorems.hex_bc.hex_82.Thm_GlobalTheory_Harm_minorProd_conj_mem_Ha
-- name    : GlobalTheory.Harm.minorProd_conj_mem_Ha
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:02:01.186941+00:00
-- url     : https://prove2.me/theorems/bc829ec9-fb4f-55a7-b4ab-4f11ffc77d54
-- title:
--   Harm: minor Prod conj mem Ha
-- statement:
--   The Harm construction uses the minor Prod conj mem Ha property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PushLettersIntCastOfIsHomogeneous.lean#L200-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PushLettersIntCastOfIsHomogeneous.lean#L200-L210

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
variable (c c')

theorem GlobalTheory.Harm.minorProd_conj_mem_Ha [Fintype T] (hΛ : ∀ v ∈ Λ, (fun k => cc (v k)) ∈ Λ')
    {e : T → Fin p → Fin n → E} {f : T → Fin q → Fin n → E}
    (he : ∀ t a, e t a ∈ Λ) (hf : ∀ t b, f t b ∈ Λ) (h : ∀ t a b, herm 1 (f t b) (e t a) = 0) :
    minorProd c c' (fun t a k => τ t (cc (e t a k))) (fun t b k => τ t (f t b k)) ∈
      Ha τ c c' Λ' := by sorry
