-- Prove2me | Theorems.hex_82.hex_4e.Thm_Formalism_FourierDecayAlt_P_PBH_op_tr
-- name    : Formalism.FourierDecayAlt.P.PBH.op_tr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:29:22.817017+00:00
-- url     : https://prove2.me/theorems/824eabda-d621-5337-b76b-f02c6f09bbc9
-- title:
--   PBH: op tr
-- statement:
--   The PBH construction uses the op tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MrelConjTranspose.lean#L162-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MrelConjTranspose.lean#L162-L171

import Definitions.hex_9f.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftVectorZeroBlock
import Definitions.hex_3b.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MrelConjTranspose
import Theorems.hex_60.hex_93.Thm_Formalism_FourierDecayAlt_P_Mx7_shS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  {z z' : Fin (2 * ρ + k + 1) → ℂ} {π : Mx k (1 + ρ) → (Wp →L[ℂ] Wp)} {π' : Mx k (1 + ρ) → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.PBH.op_tr {t : ℂ} (ht : t ≠ 0)
    (X : ActualOps k (1 + ρ) (liftVec k 1 ρ z) (liftVec k 1 ρ z') π π')
    (Xs : ActualOps k ρ z z' (fun y => π (ιLev k 1 ρ y)) (fun y => π' (ιLev k 1 ρ y))) (l : Fin ρ) (i : Fin 6)
    (Φ : RadSp k (1 + ρ) (liftVec k 1 ρ z) (liftVec k 1 ρ z') π π') :
    Xs.op l i (trL ht z z' π π' Φ) = trL ht z z' π π' (X.op (shS l) i Φ) := by sorry
