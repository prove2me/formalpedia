-- Prove2me | Theorems.hex_88.hex_2b.Thm_GlobalTheory_RealMult_GlueTwo_goodAt_rap_two
-- name    : GlobalTheory.RealMult.GlueTwo.goodAt_rap_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:16:56.021497+00:00
-- url     : https://prove2.me/theorems/882bbf6e-4fa2-5dbd-b15f-2e8fde346424
-- title:
--   Glue Two: good At rap two
-- statement:
--   The Glue Two construction uses the good At rap two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRuleAllObjOfThreeTwo.lean#L228-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRuleAllObjOfThreeTwo.lean#L228-L235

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
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.GlueTwo
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F} {R₀ : Type} [CommRing R₀] {k : ℕ}

theorem GlobalTheory.RealMult.GlueTwo.goodAt_rap_two {n : ℕ} (u : Rule (unitObj 𝔠 n) R₀ k) (r₀ : Rule (rapObj 𝔠) R₀ k)
    (H : ∀ (R : Type) [CommRing R] [Algebra R₀ R] (X : Obj F 𝔠 (Sp R)) (hn : IsUnit ((n : ℕ) : R))
      (hX : X.IsRapoport) (δ : X.DetGen), u.val R X hn δ = r₀.val R X hX δ)
    {R : Type} [CommRing R] [Algebra R₀ R] (X : Obj F 𝔠 (Sp R)) (hX : X.IsRapoport) (δ : X.DetGen) :
    GoodAt u X δ (r₀.val R X hX δ) := by sorry
