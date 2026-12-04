-- Prove2me | Theorems.hex_b2.hex_5d.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_utOf_sub_mainD
-- name    : Formalism.FourierDecayAlt.P.FormNormSumIdentities.utOf_sub_mainD
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:06:07.309565+00:00
-- url     : https://prove2.me/theorems/b25d17d4-8dd4-56f3-a57a-575b0cba89cf
-- title:
--   Form Norm Sum Identities: ut Of sub main D
-- statement:
--   The Form Norm Sum Identities construction uses the ut Of sub main D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbGermRateLowBOfParts.lean#L193-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbGermRateLowBOfParts.lean#L193-L211

import Definitions.hex_1f.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizePtG
import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_6f.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSumLeOfForm
import Definitions.hex_49.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateSplit
import Definitions.hex_e6.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbGermRateLowBOfParts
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

theorem Formalism.FourierDecayAlt.P.FormNormSumIdentities.utOf_sub_mainD {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : C.HidaSetting E Wp Wq) (s : ℕ) (hs : 2 ≤ s) (dl1 dl2 : ℝ) (Vec : C.LPt → H) (h : C.LPt) (x D : ℂ)
    (hD : D ≠ 0) :
    GermRealisation.utOf s (GermFibreKernels.vOf dl1 Vec) h x D -
                   PBK.mainD s (GermRealisation.betaL S) 1 (fun z => (fun _ => (1 : ℂ)) z • GermFibreKernels.btOf s dl2 Vec h z) x D =
      ∑ j ∈ Finset.insertNone (G.rootSet s D), aCo S s dl1 dl2 x j • Vec (PPt s h x D j) := by sorry
