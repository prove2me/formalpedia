-- Prove2me | Theorems.hex_c0.hex_d0.Thm_GlobalTheory_DefPt_Model_not_isAdelic_zero
-- name    : GlobalTheory.DefPt.Model.not_isAdelic_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:27:27.518898+00:00
-- url     : https://prove2.me/theorems/c0d0a2d9-60ab-5038-b688-80539b9cb0c4
-- title:
--   Model: not is Adelic zero
-- statement:
--   The Model construction uses the not is Adelic zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsTvalNeZero.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsTvalNeZero.lean#L50-L51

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

theorem GlobalTheory.DefPt.Model.not_isAdelic_zero [Nonempty ι] (v : HeightOneSpectrum (𝓞 K)) :
    ¬ IsAdelic (fun _ : HeightOneSpectrum (𝓞 K) => (0 : Matrix ι ι K)) := by sorry
