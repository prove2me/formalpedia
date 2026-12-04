-- Prove2me | Theorems.hex_7b.hex_50.Thm_GlobalTheory_TypeSum_CoefClos_CSm_sum
-- name    : GlobalTheory.TypeSum.CoefClos.CSm.sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:53:07.755188+00:00
-- url     : https://prove2.me/theorems/7b50f73f-b178-5384-9435-8386ea043d4f
-- title:
--   CSm: sum
-- statement:
--   The CSm construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NotMemOfMulExp.lean#L63-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NotMemOfMulExp.lean#L63-L70

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_cc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotMemOfMulExp
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CoefClos
variable {n : ℕ}
variable {ε : Fin n → Bool}

theorem GlobalTheory.TypeSum.CoefClos.CSm.sum {ι : Type} (s : Finset ι) {f : ι → Mx n → ℂ} (h : ∀ i ∈ s, CSm ε (f i)) :
    CSm ε (∑ i ∈ s, f i) := by sorry
