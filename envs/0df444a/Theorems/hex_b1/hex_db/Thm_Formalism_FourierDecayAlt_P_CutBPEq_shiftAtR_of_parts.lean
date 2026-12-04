-- Prove2me | Theorems.hex_b1.hex_db.Thm_Formalism_FourierDecayAlt_P_CutBPEq_shiftAtR_of_parts
-- name    : Formalism.FourierDecayAlt.P.CutBPEq.shiftAtR_of_parts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:53:56.660305+00:00
-- url     : https://prove2.me/theorems/b1dbffb2-ad1c-5d6d-b62d-1e7b579664bb
-- title:
--   Cut BPEq: shift At R of parts
-- statement:
--   The Cut BPEq construction uses the shift At R of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ThmBpAtEqOfShiftR.lean#L153-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ThmBpAtEqOfShiftR.lean#L153-L192

import Definitions.hex_7a.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBPEqShift
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_a0.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThmBpAtEqOfShiftR
import Theorems.hex_65.hex_67.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_up
import Theorems.hex_6a.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pp
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBPEq
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TBB Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [instance] ShiftAtR.iNp ShiftAtR.iIp ShiftAtR.iFp ShiftAtR.iNm ShiftAtR.iIm ShiftAtR.iFm

theorem Formalism.FourierDecayAlt.P.CutBPEq.shiftAtR_of_parts (hC : CellIdSh) : ∃ c₃ : ℝ, ∀ (P : M.Par) (Wp Wq Wqp Wqm : Type)
    [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
    [NormedAddCommGroup Wqp] [InnerProductSpace ℂ Wqp] [FiniteDimensional ℂ Wqp]
    [NormedAddCommGroup Wqm] [InnerProductSpace ℂ Wqm] [FiniteDimensional ℂ Wqm]
    (p : KB.Pl P Wp Wq) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (b : ℝ) (n₀ : ℕ) (A₀ : ℝ)
    (up up' um um' : ℕ → ℝ) (pp : KB.Pl (shP P up up') Wp Wqp) (pm : KB.Pl (shP P um um') Wp Wqm)
    (Ap : B.Mat P.k P.r → (Wqp →L[ℂ] Wq)) (Am : B.Mat P.k P.r → (Wqm →L[ℂ] Wq)),
    SwapTie p pp → SwapTie p pm →
    WigEquiv p.T.base.z p.T.base.z' p.T.base.π' pp.T.base.π' Ap →
    WigEquiv p.T.base.z p.T.base.z' p.T.base.π' pm.T.base.π' Am →
    PolyOp (n₀ * (P.r + 1)) Ap → PolyOp (n₀ * (P.r + 1)) Am →
    WigUpper p.T.base.z p.T.base.z' n₀ Ap → WigUpper p.T.base.z p.T.base.z' n₀ Am →
    WigLower p.T.base.z p.T.base.z' b n₀ Ap Am →
    c₃ * ((P.r : ℝ) + 1) ^ 2 * ((P.r : ℝ) * ((2 * P.r + P.k + 1 : ℕ) : ℝ) + 1) ≤ A₀ → B.InCC A₀ 1 f →
    ∃ S : ShiftAtR p f b n₀, S.up = up ∧ S.up' = up' ∧ S.um = um ∧ S.um' = um' ∧ S.pp.l0 = pp.l0 ∧
      S.pm.l0 = pm.l0 := by sorry
