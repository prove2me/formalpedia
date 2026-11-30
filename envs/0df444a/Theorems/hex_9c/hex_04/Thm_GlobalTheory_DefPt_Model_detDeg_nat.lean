-- Prove2me | Theorems.hex_9c.hex_04.Thm_GlobalTheory_DefPt_Model_detDeg_nat
-- name    : GlobalTheory.DefPt.Model.detDeg_nat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:21:13.141221+00:00
-- url     : https://prove2.me/theorems/9c043e8a-ccc7-55a6-ae20-e0b28ae1cc90
-- title:
--   Model: det Deg nat
-- statement:
--   The Model construction uses the det Deg nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsTvalNeZero.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsTvalNeZero.lean#L65-L67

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

theorem GlobalTheory.DefPt.Model.detDeg_nat {n : ℕ} (hn : n ≠ 0) :
    detDeg (fun _ : HeightOneSpectrum (𝓞 K) => !![(n : K)]) (fun _ => 1) = Real.log n := by sorry
