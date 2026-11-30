-- Prove2me | Theorems.hex_cd.hex_1c.Thm_GlobalTheory_PolarU_SinhcPres_summable_sinhc
-- name    : GlobalTheory.PolarU.SinhcPres.summable_sinhc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:16:39.203534+00:00
-- url     : https://prove2.me/theorems/cd1cb87c-213e-5d57-9f60-04fa26460558
-- title:
--   Sinhc Pres: summable sinhc
-- statement:
--   The Sinhc Pres construction uses the summable sinhc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SinhcAdjointApplyMatrixUpperRightBlockElementP.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SinhcAdjointApplyMatrixUpperRightBlockElementP.lean#L39-L48

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_7a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SinhcAdjointApplyMatrixUpperRightBlockElementP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolarU GlobalTheory.PolarU.SinhcPres
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
variable {p q : ℕ}

theorem GlobalTheory.PolarU.SinhcPres.summable_sinhc {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    Summable fun k : ℕ => (((2 * k + 1).factorial : ℂ)⁻¹) • A ^ (2 * k) := by sorry
