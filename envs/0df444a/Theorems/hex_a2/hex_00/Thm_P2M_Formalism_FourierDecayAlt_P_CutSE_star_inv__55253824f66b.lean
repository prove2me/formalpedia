-- Prove2me | Theorems.hex_a2.hex_00.Thm_P2M_Formalism_FourierDecayAlt_P_CutSE_star_inv__55253824f66b
-- name    : P2M_Formalism_FourierDecayAlt_P_CutSE_star_inv__55253824f66b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:02:29.611005+00:00
-- url     : https://prove2.me/theorems/a2007135-609b-50c2-ae2e-34a18abc466a
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut SE star inv  55253824f66b: P2 M Formalism Fourier Decay Alt P Cut SE star inv  55253824f66b
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut SE star inv  55253824f66b construction uses the P2 M Formalism Fourier Decay Alt P Cut SE star inv  55253824f66b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SiteZeroMatrixEntry.lean#L179-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SiteZeroMatrixEntry.lean#L179-L185

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_9e.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SiteZeroMatrixEntry
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

theorem P2M_Formalism_FourierDecayAlt_P_CutSE_star_inv__55253824f66b {b bi : A} (hb : star b = b) (h1 : b * bi = 1) (h2 : bi * b = 1) : star bi = bi := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutSE».«star_inv'» := P2M_Formalism_FourierDecayAlt_P_CutSE_star_inv__55253824f66b
