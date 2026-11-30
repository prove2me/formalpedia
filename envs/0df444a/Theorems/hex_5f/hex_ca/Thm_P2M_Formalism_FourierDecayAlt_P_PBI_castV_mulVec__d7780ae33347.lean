-- Prove2me | Theorems.hex_5f.hex_ca.Thm_P2M_Formalism_FourierDecayAlt_P_PBI_castV_mulVec__d7780ae33347
-- name    : P2M_Formalism_FourierDecayAlt_P_PBI_castV_mulVec__d7780ae33347
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:57:44.471799+00:00
-- url     : https://prove2.me/theorems/5fca5242-3703-52f2-b842-b3adfcfbe882
-- title:
--   P2 M Formalism Fourier Decay Alt P PBI cast V mul Vec  d7780ae33347: P2 M Formalism Fourier Decay Alt P PBI cast V mul Vec  d7780ae33347
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBI cast V mul Vec  d7780ae33347 construction uses the P2 M Formalism Fourier Decay Alt P PBI cast V mul Vec  d7780ae33347 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianFormAnisotropicPart.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianFormAnisotropicPart.lean#L14-L17

import Definitions.hex_35.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadCorrespondenceOfParts
import Definitions.hex_4a.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormAnisotropicPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {k : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_PBI_castV_mulVec__d7780ae33347 {a b : ℕ} (h : a = b) (M : B.Mat k a) (v : Fin (2 * a + k + 1) → ℂ) :
    D.castV h (M *ᵥ v) = D.castM h M *ᵥ D.castV h v := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBI».«castV_mulVec'» := P2M_Formalism_FourierDecayAlt_P_PBI_castV_mulVec__d7780ae33347
