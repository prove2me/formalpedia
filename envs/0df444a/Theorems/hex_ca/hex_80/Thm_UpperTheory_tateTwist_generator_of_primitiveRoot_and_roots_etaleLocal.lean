-- Prove2me | Theorems.hex_ca.hex_80.Thm_UpperTheory_tateTwist_generator_of_primitiveRoot_and_roots_etaleLocal
-- name    : UpperTheory.tateTwist_generator_of_primitiveRoot_and_roots_etaleLocal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:41:20.143071+00:00
-- url     : https://prove2.me/theorems/ca80aae6-dde0-573e-b91b-0f575d5d6e8f
-- title:
--   Upper Theory: tate Twist generator of primitive Root and roots etale Local
-- statement:
--   The Upper Theory construction uses the tate Twist generator of primitive Root and roots etale Local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TateTwistGeneratorOfPrimitiveRootAndRootsEtaleLo.lean#L8-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TateTwistGeneratorOfPrimitiveRootAndRootsEtaleLo.lean#L8-L29

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_EtaleProperBaseChange
import Definitions.hex_c7.hex_1d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_A6supp
import Definitions.hex_40.hex_b8.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_TateTwistSectionsLocallyGenerated
import Definitions.hex_71.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_EtaleLocalPrimitiveRootAndRootsOfUnity
import Definitions.hex_fc.hex_cc.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TateTwistGeneratorOfPrimitiveRootAndRootsEtaleLo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex UpperTheory.Et

theorem UpperTheory.tateTwist_generator_of_primitiveRoot_and_roots_etaleLocal :
    ∀ (q : ℕ) [NeZero q] (i : ℤ) (U : Scheme.{0}), (∀ ζ : GlobalTheory.EtC.Prim q Γ(U, ⊤), Gen Scheme.etaleTopology q (GlobalTheory.EtC.tw q i).obj (GlobalTheory.EtC.twGen i ζ)) ∧ (UpperTheory.Et.Inv q U → LocT Scheme.etaleTopology U fun V _ => Nonempty (GlobalTheory.EtC.Prim q Γ(V, ⊤))) := by sorry
