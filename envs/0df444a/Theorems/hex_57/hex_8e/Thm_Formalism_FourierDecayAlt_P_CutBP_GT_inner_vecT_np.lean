-- Prove2me | Theorems.hex_57.hex_8e.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_inner_vecT_np
-- name    : Formalism.FourierDecayAlt.P.CutBP.GT.inner_vecT_np
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:54:25.9088+00:00
-- url     : https://prove2.me/theorems/578ebef7-d94c-533b-81d0-c674e1afad39
-- title:
--   GT: inner vec T np
-- statement:
--   The GT construction uses the inner vec T np property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermTopD.lean#L71-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermTopD.lean#L71-L75

import Definitions.hex_b0.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopVec
import Definitions.hex_f6.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSumLeOfGram
import Definitions.hex_5e.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneSubPowLe
import Definitions.hex_61.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.GT
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {I : Type} [Fintype I]

theorem Formalism.FourierDecayAlt.P.CutBP.GT.inner_vecT_np (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (w : List C.Letter)
    (c : I → ℝ) (Fi : I → B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (L : I → (Wq →L[ℂ] Wp) →L[ℂ] HS Wp Wq)
    (hV : VecHyp p nn F w c Fi L) (Q Q' : C.LPt) :
    ⟪vecT p w.length c Fi L Q, vecT p w.length c Fi L Q'⟫_ℂ = TBB.NP p nn F (P.r + 1) w Q' Q := by sorry
