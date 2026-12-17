-- Prove2me | Theorems.hex_71.hex_f3.Thm_GlobalTheory_RealMult_exists_rule_allObj_of_three_two
-- name    : GlobalTheory.RealMult.exists_rule_allObj_of_three_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:17:35.405134+00:00
-- url     : https://prove2.me/theorems/71f3392f-64ed-56f1-9a7b-1ce4fa447bff
-- title:
--   Real Mult: exists rule all Obj of three two
-- statement:
--   The Real Mult construction uses the exists rule all Obj of three two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRuleAllObjOfThreeTwo.lean#L306-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRuleAllObjOfThreeTwo.lean#L306-L321

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_40.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitObj
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_48.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRuleAllObjOfThreeTwo
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RealMult

theorem GlobalTheory.RealMult.exists_rule_allObj_of_three_two :
    ∀ (F : Type) [Field F] [NumberField F] (𝔠 : FracId F) (R₀ : Type) [CommRing R₀] (k : ℕ)
      (r₀ : Rule (rapObj 𝔠) R₀ k) (s : Rule (unitObj 𝔠 3) R₀ k) (t : Rule (unitObj 𝔠 2) R₀ k),
      (∀ (R : Type) [CommRing R] [Algebra R₀ R] (X : Obj F 𝔠 (Sp R)) (h₃ : IsUnit ((3 : ℕ) : R)) (h₂ : IsUnit ((2 : ℕ) : R))
        (δ : X.DetGen), s.val R X h₃ δ = t.val R X h₂ δ) →
      (∀ (R : Type) [CommRing R] [Algebra R₀ R] (X : Obj F 𝔠 (Sp R)) (h₃ : IsUnit ((3 : ℕ) : R)) (hX : X.IsRapoport)
        (δ : X.DetGen), s.val R X h₃ δ = r₀.val R X hX δ) →
      (∀ (R : Type) [CommRing R] [Algebra R₀ R] (X : Obj F 𝔠 (Sp R)) (h₂ : IsUnit ((2 : ℕ) : R)) (hX : X.IsRapoport)
        (δ : X.DetGen), t.val R X h₂ δ = r₀.val R X hX δ) →
      ∃ r : Rule (trivialObjectCondition 𝔠) R₀ k, ∀ (R : Type) [CommRing R] [Algebra R₀ R] (X : Obj F 𝔠 (Sp R)) (hX : X.IsRapoport)
        (δ : X.DetGen), r.val R X trivial δ = r₀.val R X hX δ := by sorry
