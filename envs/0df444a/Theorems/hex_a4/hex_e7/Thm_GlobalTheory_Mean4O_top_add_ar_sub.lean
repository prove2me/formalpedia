-- Prove2me | Theorems.hex_a4.hex_e7.Thm_GlobalTheory_Mean4O_top_add_ar_sub
-- name    : GlobalTheory.Mean4O.top_add_ar_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T10:58:57.242658+00:00
-- url     : https://prove2.me/theorems/a4e7d29a-5bf7-52f5-9c15-ce8541c02027
-- title:
--   Mean4 O: top add ar sub
-- statement:
--   The Mean4 O construction uses the top add ar sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopIntersectionDifferenceFormula.lean#L66-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopIntersectionDifferenceFormula.lean#L66-L76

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

theorem GlobalTheory.Mean4O.top_add_ar_sub : ∀ (e : ℕ) (M : Man e) (K : Calc M) (v : K.V) (u : M.Fun), M.Smooth u →
    K.top (v + K.ar u) - K.top v = ∑ i ∈ Finset.range (e + 1),
      M.int (fun l : Fin e => if (l : ℕ) < i then K.c1 (v + K.ar u) else K.c1 v) u := by sorry
