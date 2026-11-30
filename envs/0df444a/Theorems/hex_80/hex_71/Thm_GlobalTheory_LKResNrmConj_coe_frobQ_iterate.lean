-- Prove2me | Theorems.hex_80.hex_71.Thm_GlobalTheory_LKResNrmConj_coe_frobQ_iterate
-- name    : GlobalTheory.LKResNrmConj.coe_frobQ_iterate
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:24:16.640873+00:00
-- url     : https://prove2.me/theorems/8071aa23-7452-5172-af1e-c880837deb5f
-- title:
--   LKRes Nrm Conj: coe frob Q iterate
-- statement:
--   The LKRes Nrm Conj construction uses the coe frob Q iterate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdIterateTwistedConj.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdIterateTwistedConj.lean#L11-L17

import Mathlib
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_7f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdIterateTwistedConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKRes
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKResNrmConj
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))

theorem GlobalTheory.LKResNrmConj.coe_frobQ_iterate (r k : ℕ) (b : Qr p r) :
    (((⇑(frobQ p r))^[k] b : Qr p r) : PadicAlgCl p) = (frobK p (Q0 p) ^ k) (b : PadicAlgCl p) := by sorry
