-- Prove2me | Theorems.hex_60.hex_d0.Thm_GlobalTheory_LambdaValuationPowers_exists_eq_sub_of_mem_cob
-- name    : GlobalTheory.LambdaValuationPowers.exists_eq_sub_of_mem_cob
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T15:03:01.466139+00:00
-- url     : https://prove2.me/theorems/60d000d4-48f2-5026-b378-6f43409ba432
-- title:
--   Lambda Valuation Powers: exists eq sub of mem cob
-- statement:
--   The Lambda Valuation Powers construction uses the exists eq sub of mem cob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsEqSubOfMemCob.lean#L107-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsEqSubOfMemCob.lean#L107-L118

import Mathlib
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_ac.hex_6b.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_ValuationIntCastLtOneIff
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsEqSubOfMemCob
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open GlobalTheory GlobalTheory.LambdaValuationPowers
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]
variable {c : Coef l} {A : ValuationSubring Ω} {j : Ω →+* Qbar l}

theorem GlobalTheory.LambdaValuationPowers.exists_eq_sub_of_mem_cob (hj : ReciprocityTheory.Neutral.Cmp.Compat l A j) {f : G ℚ Ω → Qbar l} (hf : f ∈ cob c A j) :
    ∃ x : Qbar l, ‖x‖ ≤ 1 ∧ ∀ (σ : Qbar l ≃+* Qbar l) (s : G ℚ Ω), (∀ w, j (s w) = σ (j w)) → (∀ a ∈ c.O, σ a = a) →
      f s = σ x - x := by sorry
