-- Prove2me | Theorems.hex_b8.hex_cf.Thm_GlobalTheory_ChowHt_Associativity_ringKrullDim_quotient_add_one_le
-- name    : GlobalTheory.ChowHt.Associativity.ringKrullDim_quotient_add_one_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:02:54.534277+00:00
-- url     : https://prove2.me/theorems/b8cff51e-fc28-4851-821f-ce2ec1a316cd
-- title:
--   Associativity: ring Krull Dim quotient add one le
-- statement:
--   The Associativity construction uses the ring Krull Dim quotient add one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertDegreeEqSumOverComponents.lean#L160-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertDegreeEqSumOverComponents.lean#L160-L166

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
variable {k : Type} [Field k] {N : ℕ}
local notation "S" => MvPolynomial (Fin N) k

theorem GlobalTheory.ChowHt.Associativity.ringKrullDim_quotient_add_one_le {P I : Ideal S} [P.IsPrime] (h : P < I) :
    ringKrullDim (S ⧸ I) + 1 ≤ ringKrullDim (S ⧸ P) := by sorry
