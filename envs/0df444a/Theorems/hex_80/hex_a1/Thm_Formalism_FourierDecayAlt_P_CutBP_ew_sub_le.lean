-- Prove2me | Theorems.hex_80.hex_a1.Thm_Formalism_FourierDecayAlt_P_CutBP_ew_sub_le
-- name    : Formalism.FourierDecayAlt.P.CutBP.ew_sub_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:44:13.78542+00:00
-- url     : https://prove2.me/theorems/80a1863f-0cb2-5dfe-a3dc-07c4c1d94210
-- title:
--   Cut BP: ew sub le
-- statement:
--   The Cut BP construction uses the ew sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DominatedL2TruncationBoundHolds.lean#L80-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DominatedL2TruncationBoundHolds.lean#L80-L96

import Definitions.hex_3f.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFApxDom
import Definitions.hex_bd.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFApxDomThQ
import Definitions.hex_f1.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2OperatorBoundHolds
import Definitions.hex_73.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2TruncationBoundHolds
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX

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

theorem Formalism.FourierDecayAlt.P.CutBP.ew_sub_le (p : KB.Pl P Wp Wq) {A : ℝ} (hT : JF.TransportedAlt P.k P.r A 0) {X Y : B.Mat P.k P.r → (Wq →L[ℂ] Wp)}
    (hX : B.InCC A 0 X) (hY : B.InCC A 0 Y) (c : Fin (P.r + 1) → ℂ) :
    TBB.Ew p (fun _ => 1) (fun g => X g - Y g) (P.r + 1) [] (TBB.bigPt P.r c) ≤
      2 * TBB.Ew p (fun _ => 1) X (P.r + 1) [] (TBB.bigPt P.r c) +
        2 * TBB.Ew p (fun _ => 1) Y (P.r + 1) [] (TBB.bigPt P.r c) := by sorry
