-- Prove2me | Theorems.hex_b9.hex_99.Thm_Formalism_FourierDecayAlt_P_CutBP_ew_eq_weight
-- name    : Formalism.FourierDecayAlt.P.CutBP.ew_eq_weight
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:31:37.941397+00:00
-- url     : https://prove2.me/theorems/b999db4b-fcd8-5da8-9b8d-e4581baca5b8
-- title:
--   Cut BP: ew eq weight
-- statement:
--   The Cut BP construction uses the ew eq weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DominatedL2OperatorBoundHolds.lean#L93-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DominatedL2OperatorBoundHolds.lean#L93-L134

import Definitions.hex_1b.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDom
import Definitions.hex_4b.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDomCutInt
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_5d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDCCLower
import Definitions.hex_f1.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2OperatorBoundHolds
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
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.ew_eq_weight (p : KB.Pl P Wp Wq) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (c : Fin (P.r + 1) → ℂ)
    (hd : ∀ a, c a ≠ 0) :
    TBB.Ew p (fun _ => 1) F (P.r + 1) [] (TBB.bigPt P.r c) =
      bcWeight P.k P.r (Tz P.k P.r p.T.base.z) (Tz P.k P.r p.T.base.z') ((fun j => c j.castSucc), c (Fin.last P.r)) *
        ‖B.hsVec (B.JF p.T.base F (bigCell P.k P.r (fun j => c j.castSucc) (p.T.base.μsec (c (Fin.last P.r)))))‖ ^ 2 := by sorry
