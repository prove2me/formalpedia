-- Prove2me | Theorems.hex_d0.hex_1a.Thm_MetricMSO_Compiled_model_answer_correct
-- name    : MetricMSO.Compiled.model_answer_correct
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T07:45:54.771722+00:00
-- url     : https://prove2.me/theorems/d01af231-a320-4106-afc2-cf5bec6cf219
-- title:
--   Exact CMSO outputs from a represented solution family, including optimal witnesses
-- statement:
--   On every instance represented by the marking model, the result of its semiring dynamic program is a correct answer to the selected one of all six public tasks. Costs are arbitrary signed integers and ties are counted exactly.
-- source:
--   Chakraborty, Ordyniak and Siebertz, Model Checking for Metric Extensions of Monadic Second-Order Logic, arXiv:2610.41974, Definition 2.7 and Theorem 2.8, pp. 16-17. Auxiliary bit-complexity lemma.

import Mathlib
import Definitions.hex_da.hex_71.Def_MetricMSO_CompiledModel
open MetricMSO MetricMSO.Compiled

namespace MetricMSO.Compiled

theorem model_answer_correct (p : Model) (task : Task) (I : Instance) (φ : Formula)
    (rV rE : ℕ) (w : Weights I rV rE) (h : Presents p task I φ rV rE w) :
    CorrectAnswer task I φ rV rE w (p.answer task) := by sorry

end MetricMSO.Compiled
