-- Prove2me | Theorems.hex_6d.hex_5d.Thm_GlobalTheory_DefPt_isAdelic_one
-- name    : GlobalTheory.DefPt.isAdelic_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:27:26.2233+00:00
-- url     : https://prove2.me/theorems/6d5df26b-c07b-5548-9b74-9c97e298aff3
-- title:
--   Def Pt: is Adelic one
-- statement:
--   The Def Pt construction uses the is Adelic one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAdelicOne.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAdelicOne.lean#L40-L44

import Mathlib
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefPt
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl MvPolynomial
open scoped Matrix
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.DefPt.isAdelic_one : IsAdelic (fun _ : HeightOneSpectrum (𝓞 K) => (1 : Matrix ι ι K)) := by sorry
