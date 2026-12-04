-- Prove2me | Theorems.hex_69.hex_6b.Thm_Formalism_FourierDecayAlt_P_CutBP_topPair_re_cs
-- name    : Formalism.FourierDecayAlt.P.CutBP.topPair_re_cs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:21:34.915484+00:00
-- url     : https://prove2.me/theorems/696bc63a-ba27-564f-9b60-09c4f0231242
-- title:
--   Cut BP: top Pair re cs
-- statement:
--   The Cut BP construction uses the top Pair re cs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFId.lean#L82-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFId.lean#L82-L96

import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_67.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_PtwCut
import Definitions.hex_9e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFId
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
open Classical
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.topPair_re_cs (p : KB.Pl P Wp Wq) (u v : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (w : List C.Letter)
    (γ : C.LPt) :
    |(topPair p u v w γ).re| ≤ ((topPair p u u w γ).re + (topPair p v v w γ).re) / 2 := by sorry
