-- Prove2me | Theorems.hex_81.hex_af.Thm_UpperTheory_constantTerm_leviRestriction_moderateGrowth
-- name    : UpperTheory.constantTerm_leviRestriction_moderateGrowth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T01:07:36.862508+00:00
-- url     : https://prove2.me/theorems/81af60f0-46f0-50b4-8f6b-da9b29028e2e
-- title:
--   Upper Theory: constant Term levi Restriction moderate Growth
-- statement:
--   The Upper Theory construction uses the constant Term levi Restriction moderate Growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ConstantTermLeviRestrictionModerateGrowth.lean#L102-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ConstantTermLeviRestrictionModerateGrowth.lean#L102-L141

import Definitions.hex_9d.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CapRDefs
import Definitions.hex_2b.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_ContinuousLev
import Definitions.hex_96.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_GoodSmul
import Definitions.hex_1b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeMulIncl
import Definitions.hex_b1.hex_b8.Def_Development_AutomorphicArithmetic_WhittakerHecke_ConstantTermLeviRestrictionModerateGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace UpperTheory.ConvolutionTheory.BW

theorem UpperTheory.constantTerm_leviRestriction_moderateGrowth :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (r s : ℕ) (φ : Sm E (r + s)) (Φ : Sm E r) (x : GA E r) (m : GA E s), 0 < r → Umg φ →
          (∀ γ : GL (Fin r) E, x * ratGL E r γ = ratGL E r γ * x) →
          (∀ g, Φ.1 g = AutomorphicForm.constantTerm r φ.1 (lev (Ad E) r s (x * g, m))) → Umg Φ := by sorry
