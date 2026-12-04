-- Prove2me | Theorems.hex_a8.hex_40.Thm_Formalism_FourierDecayAlt_P_CutBP_ew_Gpow_le
-- name    : Formalism.FourierDecayAlt.P.CutBP.ew_Gpow_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:45:05.126212+00:00
-- url     : https://prove2.me/theorems/a84049cb-674b-59b9-8355-cba6899a935e
-- title:
--   Cut BP: ew Gpow le
-- statement:
--   The Cut BP construction uses the ew Gpow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DominatedL2TruncationBoundHolds.lean#L111-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DominatedL2TruncationBoundHolds.lean#L111-L129

import Definitions.hex_3f.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFApxDom
import Definitions.hex_bd.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFApxDomThQ
import Definitions.hex_f1.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2OperatorBoundHolds
import Definitions.hex_73.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2TruncationBoundHolds
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.ew_Gpow_le (p : KB.Pl P Wp Wq) (Z : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (p₀ N : ℕ) (c : Fin (P.r + 1) → ℂ) :
    ‖TBB.Gp p (TBB.bigPt P.r c)‖ ^ (2 * p₀ - N) * TBB.Ew p (fun _ => 1) Z (P.r + 1) [] (TBB.bigPt P.r c) ≤
      TBB.Ew p (fun _ => 1) Z (P.r + 1) [] (TBB.bigPt P.r c) +
        TBB.Ew p (fun _ => 1) (fun g => ((Gf P.k P.r p.T.base.z p.T.base.z' g ^ p₀ : ℝ) : ℂ) • Z g) (P.r + 1) []
          (TBB.bigPt P.r c) := by sorry
