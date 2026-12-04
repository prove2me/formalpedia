-- Prove2me | Theorems.hex_84.hex_29.Thm_Formalism_FourierDecayAlt_P_PTieH_lev_ind_her
-- name    : Formalism.FourierDecayAlt.P.PTieH.lev_ind_her
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:57:21.985181+00:00
-- url     : https://prove2.me/theorems/8429a278-1ec4-514b-8c73-a984ae2bb8c9
-- title:
--   PTie H: lev ind her
-- statement:
--   The PTie H construction uses the lev ind her property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PtieLevTransportHerOf.lean#L162-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PtieLevTransportHerOf.lean#L162-L360

import Definitions.hex_66.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelTransport
import Definitions.hex_68.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermMulVecMulVec
import Definitions.hex_3e.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtieLevTransportHerOf
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_8e.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_ci
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PTieH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.PTieB Formalism.FourierDecayAlt.P.PTieL
set_option maxHeartbeats 4000000

theorem Formalism.FourierDecayAlt.P.PTieH.lev_ind_her {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par)
    (T : D.LevTower P.k P.r Wp Wq) (hT : D.TowerNormalised T) (hP : IsPlace P T.base.z T.base.z' T.base.π T.base.π')
    (X : ActualOps P.k P.r T.base.z T.base.z' T.base.π T.base.π') (μ : Measure (Mt P.k P.r))
    (L : R.LevelData (Pr (RadSp P.k P.r T.base.z T.base.z' T.base.π T.base.π')) P.r)
    (st : Fr.Start (Pr (RadSp P.k P.r T.base.z T.base.z' T.base.π T.base.π'))) (l0 : ℕ)
    (hD : P5.IsData P T.base.z T.base.z' T.base.π T.base.π' X μ L st l0) (hl1 : 1 ≤ l0) (hl2 : l0 ≤ P.k)
    (Bs : B.RealPlaceData P.k P.r Wp Wq) (κ0 : ℂ) (hκ0 : ∀ F, B.JF Bs F = κ0 • B.JF T.base F)
    (hS : PTie.SliceStepHer) (c : Fin P.r → ℂ) :
    ∀ (j : ℕ) (hj : j ≤ P.r), (∀ l : Fin P.r, l.val < j → c l ≠ 0) →
    ∃ (Xj : ActualOps (JC.parLev P j).k (JC.parLev P j).r (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π')
      (μj : Measure (Mt P.k (P.r - j)))
      (Lj : R.LevelData (Pr (RadSp P.k (P.r - j) (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π')) (P.r - j))
      (stj : Fr.Start (Pr (RadSp P.k (P.r - j) (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π')))
      (Tj : RadSp P.k P.r T.base.z T.base.z' T.base.π T.base.π' →ₗ[ℂ]
        RadSp P.k (P.r - j) (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π'),
      P5.IsData (JC.parLev P j) (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π' Xj μj Lj stj l0 ∧
      KB.ZetaNorm (T.bs j) μj ∧
      (∀ Φ c'' g, (Tj Φ : Fn P.k (P.r - j) (Wq →L[ℂ] Wp)) c'' g =
        (Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) (P5.glue ⟨j, by omega⟩ c (PTie.shiftCf ⟨j, by omega⟩ c''))
          (D.castM (by omega) (ιLev P.k j (P.r - j) g))) ∧
      (∃ κ : ℝ, 0 < κ ∧ ∀ Φ Ψ c'', P5.pairAt μj (Tj Φ) (Tj Ψ) c'' =
        (κ : ℂ) * P5.pairAt μ Φ Ψ (P5.glue ⟨j, by omega⟩ c (PTie.shiftCf ⟨j, by omega⟩ c''))) ∧
      (∀ l : Fin (P.r - j), Rel Tj (L.p ⟨l.val + j, by omega⟩) (Lj.p l) ∧
        Rel Tj (L.c ⟨l.val + j, by omega⟩) (Lj.c l) ∧ Rel Tj (L.ci ⟨l.val + j, by omega⟩) (Lj.ci l)) ∧
      (∀ (n : ℕ) (hn : n + j ≤ P.r) (Y : ℂ),
        MRel Tj (P5.QQi L st ⟨n + j, by omega⟩ Y) (P5.QQi Lj stj ⟨n, by omega⟩ Y)) ∧
      (∀ g, P5.zeta P.k P.r T.base.z T.base.z' (D.castM (by omega) (ιLev P.k j (P.r - j) g)) =
        P5.zeta P.k (P.r - j) (T.bs j).z (T.bs j).z' g) ∧
      ∀ (S : Type) [Fintype S] [DecidableEq S],
        ∀ Φ ∈ herKc S P T.base.z T.base.z' T.base.π T.base.π' L st l0 Bs ⟨j, by omega⟩,
          Tj Φ ∈ herKc S (JC.parLev P j) (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π' Lj stj l0 (T.bs j) 0
  := by sorry
