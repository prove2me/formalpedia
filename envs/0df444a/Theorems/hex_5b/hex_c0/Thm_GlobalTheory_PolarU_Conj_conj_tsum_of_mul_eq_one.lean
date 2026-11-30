-- Prove2me | Theorems.hex_5b.hex_c0.Thm_GlobalTheory_PolarU_Conj_conj_tsum_of_mul_eq_one
-- name    : GlobalTheory.PolarU.Conj.conj_tsum_of_mul_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:16:32.856634+00:00
-- url     : https://prove2.me/theorems/5bc02e7c-2cae-5d9a-a1b0-fb3db07cccb9
-- title:
--   Conj: conj tsum of mul eq one
-- statement:
--   The Conj construction uses the conj tsum of mul eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PolarJacobianBlockDiagConjInvariant.lean#L21-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PolarJacobianBlockDiagConjInvariant.lean#L21-L35

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_15.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarJacobianBlockDiagConjInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolarU GlobalTheory.PolarU.Conj
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
open scoped Kronecker

theorem GlobalTheory.PolarU.Conj.conj_tsum_of_mul_eq_one {n : Type} [Fintype n] [DecidableEq n] (A A' : Matrix n n ℂ)
    (h : A * A' = 1) (f : ℕ → Matrix n n ℂ) :
    A * (∑' m, f m) * A' = ∑' m, A * f m * A' := by sorry
