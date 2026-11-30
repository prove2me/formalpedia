-- Prove2me | Theorems.hex_c5.hex_bc.Thm_CompanionTheory_Groth_toR_mulR
-- name    : CompanionTheory.Groth.toR_mulR
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:45:01.146979+00:00
-- url     : https://prove2.me/theorems/c5bc9727-5672-5c17-a231-6792e5ada1be
-- title:
--   Groth: to R mul R
-- statement:
--   The Groth construction uses the to R mul R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/SingleEqSmulSingle.lean#L167-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/SingleEqSmulSingle.lean#L167-L167

import Mathlib
import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_44.hex_86.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_SingleEqSmulSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M Zc.Cos
set_option synthInstance.maxHeartbeats 400000
open CompanionTheory CompanionTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open GrothendieckRing
variable [Fact (Assoc k)] [Fact (Comm k)] [Fact (One k)]

theorem CompanionTheory.Groth.toR_mulR (a b : GrothGL k) : toR (mulR a b) = toR a * toR b := by sorry
