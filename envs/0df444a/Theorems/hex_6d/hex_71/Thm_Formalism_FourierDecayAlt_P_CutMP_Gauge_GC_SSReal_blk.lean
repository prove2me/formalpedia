-- Prove2me | Theorems.hex_6d.hex_71.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSReal_blk
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSReal.blk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:34:09.6899+00:00
-- url     : https://prove2.me/theorems/6d711450-b15c-5fa9-91e8-3924c2499f19
-- title:
--   SSReal: blk
-- statement:
--   The SSReal construction uses the blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTConnReal.lean#L181-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTConnReal.lean#L181-L241

import Definitions.hex_8b.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSAdjH
import Definitions.hex_7e.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSConst
import Definitions.hex_2f.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRadAdj
import Definitions.hex_cf.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnReal
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSReal
open Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π')
  (d : Q.NFData P (Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π'))) (hH : GTHyp P Bs X d)
  (e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)) (he : IsFrameB P Bs e)
include hH he

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSReal.blk (hk : KapF P Bs d e) (A Bf : M.Ty P → ℂ → ℂ) (hAB : SmAB P A Bf) (hC : ConnF P Bs d e A Bf)
    (ρ : M.Ty P) (Y : ℂ) (F : ℂ → ℂ) (hF : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (Ann P))
    (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π')
    (hΦr : ∀ σ (q : MA.Qp P.r P.TT), rawR P Bs.μsec e (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) σ q =
      (if σ = ρ then 1 else 0) * F q.1.2) (hΦP : (Formalism.FourierDecayAlt.P.NFx4.NO.Pj d ρ).1 Φ = Φ) (q : MA.Qp P.r P.TT) :
    rawR P Bs.μsec e ((X.t Y 1 0 Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) ρ q =
        M.xC P ρ Y * (-(((Complex.normSq q.1.2 : ℂ) - (P.TT : ℂ)) * (NF.dZ F q.1.2 + A ρ q.1.2 * F q.1.2)) -
          (Y + 1 / 2) * (star q.1.2 * F q.1.2)) ∧
    rawR P Bs.μsec e ((X.t Y 0 1 Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) ρ q =
        M.xC P ρ Y * (-(((Complex.normSq q.1.2 : ℂ) - (P.TT : ℂ)) * (-NF.dZb F q.1.2 + Bf ρ q.1.2 * F q.1.2)) -
          (Y - 1 / 2) * (q.1.2 * F q.1.2)) := by sorry
