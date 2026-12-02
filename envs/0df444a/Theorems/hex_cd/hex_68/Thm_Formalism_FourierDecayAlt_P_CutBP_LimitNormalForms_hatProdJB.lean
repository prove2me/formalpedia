-- Prove2me | Theorems.hex_cd.hex_68.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_hatProdJB
-- name    : Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.hatProdJB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:25:46.348794+00:00
-- url     : https://prove2.me/theorems/cd685b0a-0b73-5383-92e0-e55c332ec197
-- title:
--   Limit Normal Forms: hat Prod JB
-- statement:
--   The Limit Normal Forms construction uses the hat Prod JB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/HatKBSOf.lean#L26-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/HatKBSOf.lean#L26-L73

import Definitions.hex_85.hex_0d.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatProd
import Definitions.hex_70.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDJDJComm
import Definitions.hex_2c.hex_c2.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatKBSOf
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
open Formalism.FourierDecayAlt.P.CutMP

theorem Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.hatProdJB (hH : HatProdB) (hPoly : JDPolyOK) {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par)
    (Bs : B.RealPlaceData P.k P.r Wp Wq) (hpl : Q.IsPlace P Bs.z Bs.z' Bs.π Bs.π') (hk : 2 ≤ P.k)
    (e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)) (L : R.LevelData (MA.A P (MA.DQ P)) P.r) (he : Gauge.IsFrameB P Bs e)
    (hQ : IsGaugeQQB P Bs e) (hL : MA.IsModelLevel P (MA.DQ P) L) (N : ℕ) (u : List (MA.A P (MA.DQ P)))
    (hN : u.length ≤ N) (hu : ∀ a ∈ u, a ∈ MA.hatSet P L) :
    ∃ (m : ℕ) (b : Fin m → MA.A P (MA.DQ P)) (Th : Fin m → B.DiffOp P.k P.r Wp Wq),
      (∀ k, b k ∈ Submonoid.closure (MA.bddSet P L)) ∧
      (∀ k, B.SmoothCoef (B.GPos Bs) (Th k) ∧ B.Commutes Bs (B.GPos Bs) (Th k) ∧
        GlobCoef (Th k) (1 * ((P.r : ℝ) + 1) * nDim P.k P.r * ((N : ℝ) + 1)) ∧
        (B.opOrder (Th k) : ℝ) ≤ 1 * nDim P.k P.r * ((N : ℝ) + 1)) ∧
      ∀ (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (A : ℝ), B.CkOn ⊤ (B.GV P.k P.r) F → (∀ m : ℕ, B.InCC A m F) →
        18 * ((P.r : ℝ) + 1) ^ 4 * ((N : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3) ≤ A →
        B.JF Bs F ∈ FFB P Bs →
        MA.actA P u.prod (Gauge.trJB P Bs e (B.JF Bs F)) =
          ∑ k, MA.actA P (b k) (Gauge.trJB P Bs e (B.JF Bs (B.opApply (Th k) F))) := by sorry
