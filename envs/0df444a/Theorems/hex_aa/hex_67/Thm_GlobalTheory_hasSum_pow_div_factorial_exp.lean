-- Prove2me | Theorems.hex_aa.hex_67.Thm_GlobalTheory_hasSum_pow_div_factorial_exp
-- name    : GlobalTheory.hasSum_pow_div_factorial_exp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T00:42:27.081874+00:00
-- url     : https://prove2.me/theorems/aa67bcaa-3e37-54ed-a899-5e2ee21a35d7
-- title:
--   Global Theory: has Sum pow div factorial exp
-- statement:
--   The Global Theory construction uses the has Sum pow div factorial exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasSumFinsuppProdPowDivFactorialExp.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasSumFinsuppProdPowDivFactorialExp.lean#L11-L14

import Mathlib
import Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjMono
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumFinsuppProdPowDivFactorialExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockTransl
open Formalism.L2.Ker (VCx DVar derivAt0)
open GlobalTheory

theorem GlobalTheory.hasSum_pow_div_factorial_exp (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by sorry
