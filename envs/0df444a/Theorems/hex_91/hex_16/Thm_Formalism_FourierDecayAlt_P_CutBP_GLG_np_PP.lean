-- Prove2me | Theorems.hex_91.hex_16.Thm_Formalism_FourierDecayAlt_P_CutBP_GLG_np_PP
-- name    : Formalism.FourierDecayAlt.P.CutBP.GLG.np_PP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:50:28.980103+00:00
-- url     : https://prove2.me/theorems/91164fcb-3937-5e08-b820-20b780907116
-- title:
--   GLG: np PP
-- statement:
--   The GLG construction uses the np PP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermLowGerm.lean#L136-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermLowGerm.lean#L136-L162

import Definitions.hex_86.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLow
import Definitions.hex_c3.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateLowerBound
import Definitions.hex_6f.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSumLeOfForm
import Definitions.hex_11.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGInt
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Definitions.hex_80.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGSlice
import Definitions.hex_dc.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX_UwTop
import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Definitions.hex_91.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowGermW
import Definitions.hex_f4.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowGerm
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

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
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
open Formalism.FourierDecayAlt.P.CutBP.GLG
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.GLG.np_PP (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (hnn : ∀ y, 0 < nn y) (F F' : B.Mat P.k P.r → (Wq →L[ℂ] Wp))
    (w : List C.Letter) (b m : ℕ) (hb : 1 ≤ b) (hi : b + (m + 2) - 1 ≤ P.r)
    (hRR : ∀ a a', p.RR F (b + (m + 2) - 1) w a a' = p.RR F' (b + (m + 2) - 1) w a a')
    (h : C.LPt) (hh : D.IsLocPt h (b - 1)) (hsz : D.ptSize h + (m + 2) = b + (m + 2) - 1)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (Bf : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (Φ : G.Mat (m + 2) → V)
    (K : Set ℂ)
    (hker : ∀ q1 q2, FormNormSumIdentities.okG m K q1 → FormNormSumIdentities.okG m K q2 →
      D.formLev p.T (M.sgn P p.l0) ⟨b + (m + 2) - 1, by omega⟩ w
        (KB.slv p.T F' (b + (m + 2) - 1) hi w (FormNormSumIdentities.ptG h m q1) (by rw [FormNormSumIdentities.ptSize_ptG, hsz]))
        (KB.slv p.T F' (b + (m + 2) - 1) hi w (FormNormSumIdentities.ptG h m q2) (by rw [FormNormSumIdentities.ptSize_ptG, hsz])) =
      Bf (FormNormSumIdentities.yG U.betaU m Φ q1) (FormNormSumIdentities.yG U.betaU m Φ q2))
    (x Dv : ℂ) (hx : x ≠ 0) (hDK : Dv ∈ K) (hD : Dv ≠ 0) :
    ∀ j ∈ Finset.insertNone (G.rootSet (m + 2) ((-1) ^ (m + 3) * Dv)),
    ∀ l ∈ Finset.insertNone (G.rootSet (m + 2) ((-1) ^ (m + 3) * Dv)),
      TBB.NP p nn F (b + (m + 2) - 1) w (PP m h x Dv j) (PP m h x Dv l) =
        Bf (((lam p nn w (PP m h x Dv j) : ℝ) : ℂ) • FormNormSumIdentities.yG U.betaU m Φ (qG m x Dv j))
          (((lam p nn w (PP m h x Dv l) : ℝ) : ℂ) • FormNormSumIdentities.yG U.betaU m Φ (qG m x Dv l)) := by sorry
