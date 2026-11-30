-- Prove2me | Theorems.hex_c2.hex_27.Thm_GlobalTheory_Proof_GenericSubmoduleMonomials_map_eval_genSub
-- name    : GlobalTheory.Proof.GenericSubmoduleMonomials.map_eval_genSub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:19:37.744402+00:00
-- url     : https://prove2.me/theorems/c2276500-42cd-51c0-b955-048e643a9d42
-- title:
--   Generic Submodule Monomials: map eval gen Sub
-- statement:
--   The Generic Submodule Monomials construction uses the map eval gen Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GenericSubmoduleMonomials.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GenericSubmoduleMonomials.lean#L16-L30

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleDistinctUnitary
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenericDetPowMulHw
import Definitions.hex_8c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyDirectSumEquivOfFinrankLe
import Definitions.hex_32.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSemisimpleRepresentationTprodOfIsIrreducibleAl
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenericSubmoduleMonomials
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching GlobalTheory.GLDuality
open Formalism.REAL (fockF)
open scoped DirectSum TensorProduct Kronecker Matrix
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.GenericSubmoduleMonomials

theorem GlobalTheory.Proof.GenericSubmoduleMonomials.map_eval_genSub (n n' k : ℕ) (x : Matrix (Fin n') (Fin n) ℂ) (f : MvPolynomial (Fin n' × Fin k) ℂ) :
    map (eval (fun v : Fin n' × Fin n => x v.1 v.2)) (genSub n n' k f) =
      aeval (fun v : Fin n' × Fin k => ∑ t : Fin n, C (x v.1 t) * (X (t, v.2) : MvPolynomial (Fin n × Fin k) ℂ)) f := by sorry
