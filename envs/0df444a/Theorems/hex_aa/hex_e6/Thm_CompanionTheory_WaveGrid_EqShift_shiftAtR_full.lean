-- Prove2me | Theorems.hex_aa.hex_e6.Thm_CompanionTheory_WaveGrid_EqShift_shiftAtR_full
-- name    : CompanionTheory.WaveGrid.EqShift.shiftAtR_full
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:27:23.523514+00:00
-- url     : https://prove2.me/theorems/aae64ecb-1c16-54e5-9dc8-cfb313846e85
-- title:
--   Eq Shift: shift At R full
-- statement:
--   The Eq Shift construction uses the shift At R full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/EqShift.lean#L122-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/EqShift.lean#L122-L181

import Definitions.hex_1e.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PlaceSwapExists
import Definitions.hex_59.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFHatProdKBStmt
import Definitions.hex_70.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDJDJComm
import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadJFExists
import Definitions.hex_78.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThresholdOfLargeConstant
import Definitions.hex_af.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LUFactorOrbitBounds
import Definitions.hex_86.hex_bf.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_EqShift
import Theorems.hex_65.hex_67.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_up
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_6a.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pp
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

theorem CompanionTheory.WaveGrid.EqShift.shiftAtR_full (hW : WigExists) : ∃ Cb c₃ : ℝ, 0 ≤ Cb ∧ ∀ (P : M.Par) (Wp Wq : Type)
    [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
    (p : KB.Pl P Wp Wq) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (b : ℝ) (n₀ l : ℕ) (A₀ : ℝ),
    P.u = P.u' → 1 ≤ l → l < P.k → (2 * n₀ + 1 : ℝ) ≤ P.u' l - P.u' (l + 1) → 3 ≤ b →
    (∀ i ∈ Finset.Icc 1 P.k, |P.u' i| ≤ b) →
    c₃ * ((P.r : ℝ) + 1) ^ 2 * ((P.r : ℝ) * ((2 * P.r + P.k + 1 : ℕ) : ℝ) + 1) ≤ A₀ → JF.TransportedAlt P.k P.r A₀ 0 →
    B.InCC A₀ 1 f → B.InCC A₀ 0 f → B.JF p.T.base f ∈ FFKB p →
    ∃ S : ShiftAtR p f b n₀, S.up = P.u ∧ S.up' = uPlus P.u' l n₀ ∧ S.um = P.u ∧ S.um' = uMinus P.u' l n₀ ∧
      S.pp.l0 = l + 1 ∧ S.pm.l0 = l ∧
      KB.InDDplus2 (shP P S.up S.up') S.pp.l0 S.pp.T.base Cb S.pp.Θ ∧
      KB.InDDplus2 (shP P S.um S.um') S.pm.l0 S.pm.T.base Cb S.pm.Θ ∧
      B.JF S.pp.T.base (fun g => (f g).comp (S.Ap g)) ∈ FFKB S.pp ∧
      B.JF S.pm.T.base (fun g => (f g).comp (S.Am g)) ∈ FFKB S.pm := by sorry
