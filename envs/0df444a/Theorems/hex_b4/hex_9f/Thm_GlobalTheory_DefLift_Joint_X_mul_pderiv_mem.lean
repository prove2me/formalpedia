-- Prove2me | Theorems.hex_b4.hex_9f.Thm_GlobalTheory_DefLift_Joint_X_mul_pderiv_mem
-- name    : GlobalTheory.DefLift.Joint.X_mul_pderiv_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:46:39.539763+00:00
-- url     : https://prove2.me/theorems/b49f6f66-3575-58f7-a030-9e561c9e68e8
-- title:
--   Joint: X mul pderiv mem
-- statement:
--   The Joint construction uses the X mul pderiv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JointHighestProportional.lean#L11-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JointHighestProportional.lean#L11-L29

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Definitions.hex_7b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JointHighestProportional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
open GlobalTheory GlobalTheory.DefLift GlobalTheory.DefLift.Joint

theorem GlobalTheory.DefLift.Joint.X_mul_pderiv_mem {σ : Type} (u v : σ) (N : ℕ) (Q : MvPolynomial σ ℂ)
    (hQ : Q ∈ restrictTotalDegree σ ℂ N) : X u * pderiv v Q ∈ restrictTotalDegree σ ℂ N := by sorry
