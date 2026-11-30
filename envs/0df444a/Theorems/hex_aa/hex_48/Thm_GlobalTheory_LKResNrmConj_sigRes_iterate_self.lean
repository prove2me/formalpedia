-- Prove2me | Theorems.hex_aa.hex_48.Thm_GlobalTheory_LKResNrmConj_sigRes_iterate_self
-- name    : GlobalTheory.LKResNrmConj.sigRes_iterate_self
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:44:16.848213+00:00
-- url     : https://prove2.me/theorems/aa483b83-44dc-56ea-827a-ff009a562450
-- title:
--   LKRes Nrm Conj: sig Res iterate self
-- statement:
--   The LKRes Nrm Conj construction uses the sig Res iterate self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdIterateTwistedConj.lean#L49-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdIterateTwistedConj.lean#L49-L59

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

theorem GlobalTheory.LKResNrmConj.sigRes_iterate_self (n r : ℕ) (hr : 0 < r) (g : GL (Fin n) (KQ p K r)) :
    (⇑(sigRes p K n r))^[r] g = g := by sorry
