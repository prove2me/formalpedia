-- Prove2me | Theorems.hex_89.hex_8d.Thm_GlobalTheory_Branching_exists_poly_rowAct_coef
-- name    : GlobalTheory.Branching.exists_poly_rowAct_coef
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T09:46:53.634051+00:00
-- url     : https://prove2.me/theorems/898d7c44-1571-42b4-b5cb-83428733e03d
-- title:
--   Branching: exists poly row Act coef
-- statement:
--   The Branching construction uses the exists poly row Act coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RowActCoefPolyAndUnitaryDense.lean#L12-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RowActCoefPolyAndUnitaryDense.lean#L12-L30

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_2d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RowActCoefPolyAndUnitaryDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching
open Formalism.MainNotions.PrimeDegreeVariant (embGL Interlace)
open scoped DirectSum
open GlobalTheory GlobalTheory.Branching

theorem GlobalTheory.Branching.exists_poly_rowAct_coef (n k : ℕ) (f : MvPolynomial (Fin n × Fin k) ℂ)
    (l : Module.Dual ℂ (MvPolynomial (Fin n × Fin k) ℂ)) :
    ∃ P : MvPolynomial (Fin n × Fin n) ℂ, ∀ g : Matrix (Fin n) (Fin n) ℂ,
      l (rowAct ℂ g f) = eval (fun x => g x.1 x.2) P := by sorry
