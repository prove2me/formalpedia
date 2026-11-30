-- Prove2me | Theorems.hex_5f.hex_bb.Thm_GlobalTheory_Mean4O_symm_multilinear_telescope
-- name    : GlobalTheory.Mean4O.symm_multilinear_telescope
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:45:10.036662+00:00
-- url     : https://prove2.me/theorems/5fbb42c5-ba04-5753-933e-3e9ef10a7a37
-- title:
--   Mean4 O: symm multilinear telescope
-- statement:
--   The Mean4 O construction uses the symm multilinear telescope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopIntersectionDifferenceFormula.lean#L9-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopIntersectionDifferenceFormula.lean#L9-L64

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_83.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopIntersectionDifferenceFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O

theorem GlobalTheory.Mean4O.symm_multilinear_telescope {e : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (num : MultilinearMap ℝ (fun _ : Fin (e + 1) => V) ℝ)
    (hs : ∀ (v : Fin (e + 1) → V) (π : Equiv.Perm (Fin (e + 1))), num (v ∘ π) = num v) (x d : V) :
    num (fun _ => x + d) - num (fun _ => x) =
      ∑ i ∈ Finset.range (e + 1), num (Fin.cons d (fun l : Fin e => if (l : ℕ) < i then x + d else x)) := by sorry
