-- Prove2me | Theorems.hex_a9.hex_4c.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_ER_rw_clm__297444517fee
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_ER_rw_clm__297444517fee
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:38:53.007091+00:00
-- url     : https://prove2.me/theorems/a94cfeaf-3aec-5e5c-88ca-c38f950aa75a
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP ER rw clm  297444517fee: P2 M Formalism Fourier Decay Alt P Cut MP ER rw clm  297444517fee
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP ER rw clm  297444517fee construction uses the P2 M Formalism Fourier Decay Alt P Cut MP ER rw clm  297444517fee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutERCapAdjAsm.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutERCapAdjAsm.lean#L30-L35

import Definitions.hex_0d.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjSCut
import Definitions.hex_1f.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjFrom
import Definitions.hex_1f.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.ER
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
variable {k r : ℕ} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E']

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_ER_rw_clm__297444517fee (Λ : E →L[ℂ] E') {ψ : B.Mat k r → E} (hψ : ContDiff ℝ ∞ ψ) :
    ∀ w : List (B.Mat k r), B.Rw w (fun g => Λ (ψ g)) = fun g => Λ (B.Rw w ψ g)
  := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«ER».«rw_clm'» := P2M_Formalism_FourierDecayAlt_P_CutMP_ER_rw_clm__297444517fee
