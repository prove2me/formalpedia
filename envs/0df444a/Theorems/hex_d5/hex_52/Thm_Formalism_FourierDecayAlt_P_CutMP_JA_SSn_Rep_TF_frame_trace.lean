-- Prove2me | Theorems.hex_d5.hex_52.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_frame_trace
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF.frame_trace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:06:46.832503+00:00
-- url     : https://prove2.me/theorems/d552c14a-a78d-554f-af62-6e8bc9b9de6e
-- title:
--   TF: frame trace
-- statement:
--   The TF construction uses the frame trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepThtFacts.lean#L381-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepThtFacts.lean#L381-L416

import Definitions.hex_84.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCut
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF.frame_trace {M : Type*} [AddCommGroup M] [Module ℂ M] {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z)
    (hT : 0 < Tz k r z) (S : (Fin (2 * r + k + 1) → ℂ) → (Fin (2 * r + k + 1) → ℂ) → M)
    (hL : ∀ (c : Fin k → ℂ) (v : Fin k → Fin (2 * r + k + 1) → ℂ) (w : Fin (2 * r + k + 1) → ℂ),
      (∀ i, InW k r z (v i)) → InW k r z w → S (∑ i, c i • v i) w = ∑ i, c i • S (v i) w)
    (hR : ∀ (c : Fin k → ℂ) (v : Fin (2 * r + k + 1) → ℂ) (w : Fin k → Fin (2 * r + k + 1) → ℂ),
      InW k r z v → (∀ i, InW k r z (w i)) → S v (∑ i, c i • w i) = ∑ i, star (c i) • S v (w i))
    {F G : Fin k → Fin (2 * r + k + 1) → ℂ} (hF : Q.IsFrameOf k r [z] F) (hG : Q.IsFrameOf k r [z] G) :
    ∑ q, S (F q) (F q) = ∑ t, S (G t) (G t) := by sorry
