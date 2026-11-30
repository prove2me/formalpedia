-- Prove2me | Theorems.hex_b8.hex_b7.Thm_UpperTheory_exists_tateTwist_sections_equiv_locallyConstant
-- name    : UpperTheory.exists_tateTwist_sections_equiv_locallyConstant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T23:04:09.217011+00:00
-- url     : https://prove2.me/theorems/b8b711d8-3ad2-5f9d-8c29-07330d7078f6
-- title:
--   Upper Theory: exists tate Twist sections equiv locally Constant
-- statement:
--   The Upper Theory construction uses the exists tate Twist sections equiv locally Constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsTateTwistSectionsEquivLocallyConstant.lean#L219-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsTateTwistSectionsEquivLocallyConstant.lean#L219-L272

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_9c.hex_22.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_LocallyExactCech
import Definitions.hex_5f.hex_f7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_EtaleProperBaseChange
import Definitions.hex_c7.hex_1d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_A6supp
import Definitions.hex_40.hex_b8.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_TateTwistSectionsLocallyGenerated
import Definitions.hex_6d.hex_6e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LocallyHoldsOfForallAndMonoAndInterAndPullback
import Definitions.hex_bf.hex_b0.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleLocallyHoldsOfPointwiseCoverOrAffineLocal
import Definitions.hex_fc.hex_cc.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TateTwistGeneratorOfPrimitiveRootAndRootsEtaleLo
import Definitions.hex_8f.hex_21.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ContinuousSectionsBijectiveAdditiveNatural
import Definitions.hex_53.hex_a8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ConstantSheafCyclicGeneratorOfOrder
import Definitions.hex_09.hex_88.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsTateTwistSectionsEquivLocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open UpperTheory.Cb.SecLc

theorem UpperTheory.exists_tateTwist_sections_equiv_locallyConstant :
    ∀ (q : ℕ) [NeZero q] (i : ℤ), ∃ E : ∀ (V : Scheme.{0}), Prim q Γ(V, ⊤) → (Sec (tw q i) V ≃+ LocallyConstant V (ZMod q)), ∀ (V' V : Scheme.{0}) (g : V' ⟶ V) (ζ : Prim q Γ(V, ⊤)) (s : Sec (tw q i) V), E V' (ζ.map g.appTop.hom) (Sec.res g s) = (E V ζ s).comap ⟨g, g.continuous⟩ := by sorry
