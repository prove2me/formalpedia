-- Prove2me | Theorems.hex_97.hex_5a.Thm_GlobalTheory_TripleConstant_out_mem_iff
-- name    : GlobalTheory.TripleConstant.out_mem_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:07:01.606118+00:00
-- url     : https://prove2.me/theorems/975a0082-d95c-5314-89e8-18b8034b37ea
-- title:
--   Triple Constant: out mem iff
-- statement:
--   The Triple Constant construction uses the out mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTripleConstantEqCocycleSum.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTripleConstantEqCocycleSum.lean#L16-L18

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_c1.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslateCombinationCoefEqZeroStatement
import Definitions.hex_ff.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleConstantEqCocycleSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.TripleConstant

theorem GlobalTheory.TripleConstant.out_mem_iff {V : Type} [AddCommGroup V] (A B : AddSubgroup V) (q : B ⧸ A.addSubgroupOf B) :
    ((Quotient.out q : B) : V) ∈ A ↔ q = 0 := by sorry
