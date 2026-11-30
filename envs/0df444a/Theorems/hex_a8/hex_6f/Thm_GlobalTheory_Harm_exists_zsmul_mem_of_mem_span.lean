-- Prove2me | Theorems.hex_a8.hex_6f.Thm_GlobalTheory_Harm_exists_zsmul_mem_of_mem_span
-- name    : GlobalTheory.Harm.exists_zsmul_mem_of_mem_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:45:58.49596+00:00
-- url     : https://prove2.me/theorems/a86ffa97-3a5c-4c70-90aa-00c73f2b919e
-- title:
--   Harm: exists zsmul mem of mem span
-- statement:
--   The Harm construction uses the exists zsmul mem of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PushLettersIntCastOfIsHomogeneous.lean#L345-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PushLettersIntCastOfIsHomogeneous.lean#L345-L366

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
omit [IsCMField E]

theorem GlobalTheory.Harm.exists_zsmul_mem_of_mem_span {v : Fin n → E} (hv : v ∈ Submodule.span E (Λ : Set _)) :
    ∃ N : ℤ, N ≠ 0 ∧ N • v ∈ Λ := by sorry
