-- Prove2me | Theorems.hex_a4.hex_4c.Thm_CompanionTheory_WaveGrid_EqShift_ffkb_swap
-- name    : CompanionTheory.WaveGrid.EqShift.ffkb_swap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:27:31.607487+00:00
-- url     : https://prove2.me/theorems/a44c5a95-f826-55b7-9df4-ea67b3d38b3f
-- title:
--   Eq Shift: ffkb swap
-- statement:
--   The Eq Shift construction uses the ffkb swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/EqShift.lean#L112-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/EqShift.lean#L112-L118

import Definitions.hex_1e.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PlaceSwapExists
import Definitions.hex_59.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFHatProdKBStmt
import Definitions.hex_70.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDJDJComm
import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadJFExists
import Definitions.hex_78.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThresholdOfLargeConstant
import Definitions.hex_af.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LUFactorOrbitBounds
import Definitions.hex_86.hex_bf.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_EqShift
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_3b.hex_27.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.EqShift
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.TBB Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Matrix
  MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {P : M.Par} {Wp Wq Wq' : Type}
  [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  [NormedAddCommGroup Wq'] [InnerProductSpace ℂ Wq'] [FiniteDimensional ℂ Wq'] {u u' : ℕ → ℝ}

theorem CompanionTheory.WaveGrid.EqShift.ffkb_swap (p : KB.Pl P Wp Wq) (q : KB.Pl (shP P u u') Wp Wq') (hT : SwapTie p q)
    (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (A : B.Mat P.k P.r → (Wq' →L[ℂ] Wq))
    (hA : WigEquiv p.T.base.z p.T.base.z' p.T.base.π' q.T.base.π' A) (hAs : B.CkOn ⊤ (B.GV P.k P.r) A)
    {A₀ : ℝ} (hThr : JF.TransportedAlt P.k P.r A₀ 0) (hf : B.InCC A₀ 0 f) (hJ : B.JF p.T.base f ∈ FFKB p) :
    B.JF q.T.base (fun g => (f g).comp (A g)) ∈ FFKB q := by sorry
