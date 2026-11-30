-- Prove2me | Theorems.hex_9d.hex_51.Thm_GlobalTheory_DiscreteSeriesUnitary_exists_unitary
-- name    : GlobalTheory.DiscreteSeriesUnitary.exists_unitary
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:34:26.128151+00:00
-- url     : https://prove2.me/theorems/9d51189c-1277-5459-bfca-d71dedc5a095
-- title:
--   Discrete Series Unitary: exists unitary
-- statement:
--   The Discrete Series Unitary construction uses the exists unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryHarishChandraDiscreteSeries.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryHarishChandraDiscreteSeries.lean#L24-L26

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
import Definitions.hex_60.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHarishChandraDiscreteSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.DiscreteSeriesUnitary

theorem GlobalTheory.DiscreteSeriesUnitary.exists_unitary : ∀ (p q : ℕ) (T : GrpData p q) (D : DSRep T),
    ∃ M : UGKMod p q, M.M = D.HK := by sorry
