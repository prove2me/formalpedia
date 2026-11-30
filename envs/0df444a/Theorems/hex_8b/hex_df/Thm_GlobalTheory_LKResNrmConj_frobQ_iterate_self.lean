-- Prove2me | Theorems.hex_8b.hex_df.Thm_GlobalTheory_LKResNrmConj_frobQ_iterate_self
-- name    : GlobalTheory.LKResNrmConj.frobQ_iterate_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:37:15.014539+00:00
-- url     : https://prove2.me/theorems/8bdf98a6-a3d5-5b67-b961-0a847b3dc89c
-- title:
--   LKRes Nrm Conj: frob Q iterate self
-- statement:
--   The LKRes Nrm Conj construction uses the frob Q iterate self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdIterateTwistedConj.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdIterateTwistedConj.lean#L19-L23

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

theorem GlobalTheory.LKResNrmConj.frobQ_iterate_self (r : ℕ) (hr : 0 < r) (b : Qr p r) : (⇑(frobQ p r))^[r] b = b := by sorry
