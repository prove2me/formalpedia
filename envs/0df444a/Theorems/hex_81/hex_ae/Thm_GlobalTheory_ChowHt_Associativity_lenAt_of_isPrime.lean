-- Prove2me | Theorems.hex_81.hex_ae.Thm_GlobalTheory_ChowHt_Associativity_lenAt_of_isPrime
-- name    : GlobalTheory.ChowHt.Associativity.lenAt_of_isPrime
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:02:21.948866+00:00
-- url     : https://prove2.me/theorems/81aeee35-a860-40b7-9e90-679cf4b6309f
-- title:
--   Associativity: len At of is Prime
-- statement:
--   The Associativity construction uses the len At of is Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertDegreeEqSumOverComponents.lean#L128-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertDegreeEqSumOverComponents.lean#L128-L129

import Mathlib
import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_c3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertDegreeEqSumOverComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.ChowHt.Associativity
variable {R : Type} [CommRing R]

theorem GlobalTheory.ChowHt.Associativity.lenAt_of_isPrime (I Q : Ideal R) [h : Q.IsPrime] : lenAt I Q = (localLength I Q).toNat := by sorry
