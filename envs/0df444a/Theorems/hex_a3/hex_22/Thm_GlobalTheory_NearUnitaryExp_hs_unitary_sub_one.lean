-- Prove2me | Theorems.hex_a3.hex_22.Thm_GlobalTheory_NearUnitaryExp_hs_unitary_sub_one
-- name    : GlobalTheory.NearUnitaryExp.hs_unitary_sub_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:05:45.797932+00:00
-- url     : https://prove2.me/theorems/a3222941-597d-5c95-b12e-487dcc8ff18b
-- title:
--   Near Unitary Exp: hs unitary sub one
-- statement:
--   The Near Unitary Exp construction uses the hs unitary sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormExpSubOneLeExpNorm.lean#L71-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormExpSubOneLeExpNorm.lean#L71-L81

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_8a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormExpSubOneLeExpNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory
open GlobalTheory.NearUnitaryExp
open scoped Matrix.Norms.Frobenius
variable {n : ℕ}

theorem GlobalTheory.NearUnitaryExp.hs_unitary_sub_one {k : Matrix (Fin n) (Fin n) ℂ}
    (hk : k ∈ Matrix.unitaryGroup (Fin n) ℂ) : hs (k - 1) = 2 * n - 2 * k.trace.re := by sorry
