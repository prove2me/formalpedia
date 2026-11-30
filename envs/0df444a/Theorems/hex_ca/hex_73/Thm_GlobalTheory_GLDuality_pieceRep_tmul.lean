-- Prove2me | Theorems.hex_ca.hex_73.Thm_GlobalTheory_GLDuality_pieceRep_tmul
-- name    : GlobalTheory.GLDuality.pieceRep_tmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T09:44:45.359672+00:00
-- url     : https://prove2.me/theorems/ca73a742-bdd8-4d39-ab02-bb0de5ca2495
-- title:
--   GLDuality: piece Rep tmul
-- statement:
--   The GLDuality construction uses the piece Rep tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IrreducibleDistinctUnitary.lean#L97-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IrreducibleDistinctUnitary.lean#L97-L100

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_41.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIrreducibleSmallRepUnitary
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroMapEqZeroOfWeightNe
import Definitions.hex_5f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntertwiningGlOfUnitary
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleDistinctUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching
open scoped DirectSum TensorProduct Kronecker Matrix
noncomputable section
open GlobalTheory GlobalTheory.GLDuality
variable {H H' : Type} [Group H] [Group H'] {n n' : ℕ} (ι : H →* GL (Fin n) ℂ) (ι' : H' →* GL (Fin n') ℂ)

theorem GlobalTheory.GLDuality.pieceRep_tmul (a : Part (min n n')) (p : H × H') (v : nablaSq ℂ n (pad n a))
    (w : nablaSq ℂ n' (pad n' a)) :
    pieceRep ι ι' a p (v ⊗ₜ w) = smallRep ι (pad n a) p.1 v ⊗ₜ smallRep ι' (pad n' a) p.2 w := by sorry
