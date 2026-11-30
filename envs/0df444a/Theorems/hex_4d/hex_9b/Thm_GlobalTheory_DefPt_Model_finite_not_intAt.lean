-- Prove2me | Theorems.hex_4d.hex_9b.Thm_GlobalTheory_DefPt_Model_finite_not_intAt
-- name    : GlobalTheory.DefPt.Model.finite_not_intAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:32:09.655455+00:00
-- url     : https://prove2.me/theorems/4d9bb36d-c1be-5f79-ae31-4cb66d99e31d
-- title:
--   Model: finite not int At
-- statement:
--   The Model construction uses the finite not int At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsTvalNeZero.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsTvalNeZero.lean#L29-L33

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTvalNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefPt GlobalTheory.DefPt.Model
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl MvPolynomial GlobalTheory.DefPt
open scoped Matrix
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.DefPt.Model.finite_not_intAt (g : Matrix ι ι K) : {w : HeightOneSpectrum (𝓞 K) | ¬ IntAt w g}.Finite := by sorry
