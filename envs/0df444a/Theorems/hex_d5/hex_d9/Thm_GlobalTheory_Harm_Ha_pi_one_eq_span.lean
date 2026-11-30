-- Prove2me | Theorems.hex_d5.hex_d9.Thm_GlobalTheory_Harm_Ha_pi_one_eq_span
-- name    : GlobalTheory.Harm.Ha_pi_one_eq_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:57:55.247838+00:00
-- url     : https://prove2.me/theorems/d5d93a64-7306-4469-9f11-fa65e9bab2c5
-- title:
--   Harm: Ha pi one eq span
-- statement:
--   The Harm construction uses the Ha pi one eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PushLettersIntCastOfIsHomogeneous.lean#L486-L495
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PushLettersIntCastOfIsHomogeneous.lean#L486-L495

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
variable [NumberField K]
variable (c c')

theorem GlobalTheory.Harm.Ha_pi_one_eq_span :
    Ha τ c c' (Submodule.pi Set.univ fun _ : Fin n => (1 : Submodule (𝓞 E) E)) =
      Submodule.span (𝓞 K) (MvPolynomial.map (Int.castRingHom K) ''
        (rowHighest ℤ (κ := Fin n) c c' : Set (Poly ℤ T p q (Fin n)))) := by sorry
