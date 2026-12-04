-- Prove2me | Theorems.hex_58.hex_30.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_conjSum_eq
-- name    : Formalism.FourierDecayAlt.P.FormNormSumIdentities.conjSum_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:06:05.556167+00:00
-- url     : https://prove2.me/theorems/5830d692-2f5d-5581-be75-832ecd27a60b
-- title:
--   Form Norm Sum Identities: conj Sum eq
-- statement:
--   The Form Norm Sum Identities construction uses the conj Sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbGermRateLowBOfParts.lean#L278-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbGermRateLowBOfParts.lean#L278-L333

import Definitions.hex_1f.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizePtG
import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_6f.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSumLeOfForm
import Definitions.hex_49.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateSplit
import Definitions.hex_e6.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbGermRateLowBOfParts
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_af.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_qq
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]

theorem Formalism.FourierDecayAlt.P.FormNormSumIdentities.conjSum_eq {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (S : C.HidaSetting E Wp Wq)
    (hg : (0 : ℝ) < (S.g : ℝ)) (b m : ℕ) (dl1 dl2 μ₀ : ℝ) (Φ : G.Mat (m + 2) → V) (M : ℕ) (x D : ℂ)
    (hx : x ≠ 0) (hD : D ≠ 0) (lam : Option ℂ → ℝ)
    (h1 : ‖x‖ ^ (m + 1) * (√dl1)⁻¹ * lam none * kapB m =
      μ₀ * ((‖GermFibreKernels.fs S.G.r (S.g : ℝ) b (m + 1) x⁻¹‖ ^ (m + 1))⁻¹ *
        ‖GermFibreKernels.fs S.G.r (S.g : ℝ) b (m + 1) x⁻¹‖ ^ ((m + 1) * (M + m)) *
        ‖GermFibreKernels.fs S.G.r (S.g : ℝ) (b + (m + 1)) 1 (x ^ (m + 1) * D)‖ ^ (M - 2)))
    (h2 : ∀ z ∈ G.rootSet (m + 2) D, (((m + 2 : ℕ) : ℝ) * ‖z‖ ^ (m + 1))⁻¹ * (√dl2)⁻¹ * lam (some z) *
        Real.pi ^ ((m + 2) * (m + 1) / 2) =
      μ₀ * (‖GermFibreKernels.fs S.G.r (S.g : ℝ) (b + (m + 1)) 1 (x ^ (m + 1) * D) *
          GermFibreKernels.fs S.G.r (S.g : ℝ) b (m + 1) x⁻¹ ^ (m + 1)‖ ^ (M - 2) *
        ((((m + 2 : ℕ) : ℝ))⁻¹ * ‖GermFibreKernels.fs S.G.r (S.g : ℝ) b (m + 2) z‖ ^ ((m + 1) ^ 2)))) :
    ∑ j ∈ Finset.insertNone (G.rootSet (m + 2) D),
        conj (aCo S (m + 2) dl1 dl2 x j) • (((lam j : ℝ) : ℂ) • yG U.betaU m Φ (qq S.G.r (S.g : ℝ) b (m + 2) x D j)) =
      (μ₀ : ℂ) • (U.uD U.betaU m M Φ (GermFibreKernels.fs S.G.r (S.g : ℝ) b (m + 1) x⁻¹)
          (GermFibreKernels.fs S.G.r (S.g : ℝ) (b + (m + 1)) 1 (x ^ (m + 1) * D) * GermFibreKernels.fs S.G.r (S.g : ℝ) b (m + 1) x⁻¹ ^ (m + 1)) -
        U.aD U.betaU m M Φ (GermFibreKernels.fs S.G.r (S.g : ℝ) b (m + 1) x⁻¹)
          (GermFibreKernels.fs S.G.r (S.g : ℝ) (b + (m + 1)) 1 (x ^ (m + 1) * D) * GermFibreKernels.fs S.G.r (S.g : ℝ) b (m + 1) x⁻¹ ^ (m + 1))) := by sorry
