-- Prove2me | Theorems.hex_d4.hex_02.Thm_Formalism_FourierDecayAlt_P_CompactSupportClassLemmas_compact_support_in_class_general
-- name    : Formalism.FourierDecayAlt.P.CompactSupportClassLemmas.compact_support_in_class_general
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:49:49.233403+00:00
-- url     : https://prove2.me/theorems/d402af80-f7cd-5fd3-812c-5bc54088a097
-- title:
--   Compact Support Class Lemmas: compact support in class general
-- statement:
--   The Compact Support Class Lemmas construction uses the compact support in class general property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CompactSupportInClassGeneral.lean#L19-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CompactSupportInClassGeneral.lean#L19-L111

import Definitions.hex_56.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairL
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_b2.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactSupportInClassGeneral
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CompactSupportClassLemmas
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF Formalism.FourierDecayAlt.P.B4 Formalism.FourierDecayAlt.P.JFxG
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CompactSupportClassLemmas.compact_support_in_class_general (D : RealPlaceData k r Wp Wq) (Θ : DiffOp k r Wp Wq) (hS : SmoothCoef (GPos D) Θ)
    (hC : Commutes D (GPos D) Θ) (F F' : Mat k r → (Wq →L[ℂ] Wp))
    (hF : CkOn ⊤ (GV k r) F) (hFc : HasCompactSupport F) (hFO : ∀ g ∈ tsupport F, g ∈ GV k r → g ∈ GPos D)
    (hF' : CkOn ⊤ (GV k r) F') (hF'c : HasCompactSupport F') (hF'O : ∀ g ∈ tsupport F', g ∈ GV k r → g ∈ GPos D) :
    InCC (AB k r) 5 F ∧ InCC (AB k r) 5 F' ∧ InCC (AB k r) 5 (opApply Θ F) ∧ InCC (AB k r) 5 (opAdj Θ F') ∧
      beta D (opApply Θ F) F' = beta D F (opAdj Θ F') := by sorry
