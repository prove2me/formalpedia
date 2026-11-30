-- Prove2me | Theorems.hex_54.hex_ec.Thm_UpperTheory_exists_etale_nbhd_primitiveRoot_of_isUnit_natCast
-- name    : UpperTheory.exists_etale_nbhd_primitiveRoot_of_isUnit_natCast
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:03:36.284822+00:00
-- url     : https://prove2.me/theorems/54ec971b-dc06-5f30-a851-5e16b0672e4f
-- title:
--   Upper Theory: exists etale nbhd primitive Root of is Unit nat Cast
-- statement:
--   The Upper Theory construction uses the exists etale nbhd primitive Root of is Unit nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsEtaleNbhdPrimitiveRootOfIsUnitNatCast.lean#L51-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsEtaleNbhdPrimitiveRootOfIsUnitNatCast.lean#L51-L74

import Mathlib
import Definitions.hex_92.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_DerivUnit
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_d1.hex_1f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsEtaleNbhdPrimitiveRootOfIsUnitNatCast
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.EtC

theorem UpperTheory.exists_etale_nbhd_primitiveRoot_of_isUnit_natCast :
    ∀ (q : ℕ) [NeZero q] (X : Scheme.{0}), IsUnit ((q : ℕ) : Γ(X, ⊤)) → ∀ x : X, ∃ (V : Scheme.{0}) (f : V ⟶ X) (_ : Etale f) (y : V) (_ : Prim q Γ(V, ⊤)), f y = x := by sorry
