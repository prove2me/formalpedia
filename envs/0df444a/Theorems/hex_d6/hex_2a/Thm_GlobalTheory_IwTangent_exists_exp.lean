-- Prove2me | Theorems.hex_d6.hex_2a.Thm_GlobalTheory_IwTangent_exists_exp
-- name    : GlobalTheory.IwTangent.exists_exp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:13:17.096301+00:00
-- url     : https://prove2.me/theorems/d62af5ef-59c4-5460-8d6a-b58adb5e1ac0
-- title:
--   Iw Tangent: exists exp
-- statement:
--   The Iw Tangent construction uses the exists exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LieAlgebraOfIsCutOutByRealMatrixAlgebra.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LieAlgebraOfIsCutOutByRealMatrixAlgebra.lean#L42-L44

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_48.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraOfIsCutOutByRealMatrixAlgebra
import Theorems.hex_bd.hex_91.Thm_GlobalTheory_IwConst_IsCut_inG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
noncomputable section
open GlobalTheory GlobalTheory.IwTangent
variable {n : ℕ}
open scoped Matrix.Norms.Frobenius

theorem GlobalTheory.IwTangent.exists_exp {ε : Fin n → Bool} {X : Matrix (Fin n) (Fin n) ℂ} (hX : Formalism.REAL.inG ε X) (t : ℝ) :
    ∃ g : Formalism.REAL.UJ ε, uMat g = NormedSpace.exp (t • X) := by sorry
