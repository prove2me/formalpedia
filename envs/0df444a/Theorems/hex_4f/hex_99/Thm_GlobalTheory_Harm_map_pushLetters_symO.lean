-- Prove2me | Theorems.hex_4f.hex_99.Thm_GlobalTheory_Harm_map_pushLetters_symO
-- name    : GlobalTheory.Harm.map_pushLetters_symO
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:45:20.72414+00:00
-- url     : https://prove2.me/theorems/4f99c9c6-09ca-56ce-a5f7-999cad1f9530
-- title:
--   Harm: map push Letters sym O
-- statement:
--   The Harm construction uses the map push Letters sym O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PushLettersIntCastOfIsHomogeneous.lean#L250-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PushLettersIntCastOfIsHomogeneous.lean#L250-L265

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

theorem GlobalTheory.Harm.map_pushLetters_symO (A : Matrix (Fin n) (Fin n) E) (Λ : Submodule (𝓞 E) (Fin n → E)) :
    (symO p q τ Λ).map ((pushLetters p q τ A).restrictScalars (𝓞 K)) =
      symO p q τ (Λ.map (A.mulVecLin.restrictScalars (𝓞 E))) := by sorry
