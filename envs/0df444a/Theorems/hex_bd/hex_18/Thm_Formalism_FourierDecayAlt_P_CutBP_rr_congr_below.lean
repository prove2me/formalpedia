-- Prove2me | Theorems.hex_bd.hex_18.Thm_Formalism_FourierDecayAlt_P_CutBP_rr_congr_below
-- name    : Formalism.FourierDecayAlt.P.CutBP.rr_congr_below
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:37:27.263013+00:00
-- url     : https://prove2.me/theorems/bd188130-1f76-5df9-870b-912fb498fc0c
-- title:
--   Cut BP: rr congr below
-- statement:
--   The Cut BP construction uses the rr congr below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermContinuityAllLevels.lean#L15-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermContinuityAllLevels.lean#L15-L42

import Definitions.hex_2d.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermContinuity
import Definitions.hex_11.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGInt
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Definitions.hex_80.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGSlice
import Definitions.hex_dc.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX_UwTop
import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Definitions.hex_f1.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermContinuityAllLevels
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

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
open scoped ComplexConjugate ENNReal
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.rr_congr_below {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
    (p : KB.Pl P Wp Wq) {F F₂ : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} (hF : KB.CptCoef p.T.base F)
    (hE : ∀ g ∈ B.GV P.k P.r, F g = F₂ g) (i : ℕ) (hi : i ≤ P.r) (hi1 : 1 ≤ i) (w : List C.Letter)
    (a b : C.LPt) : p.RR F i w a b = p.RR F₂ i w a b := by sorry
