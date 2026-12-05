-- Prove2me | Theorems.hex_6a.hex_db.Thm_P2M_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_castM_mul__9a5ca6f6d021
-- name    : P2M_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_castM_mul__9a5ca6f6d021
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:54:38.16951+00:00
-- url     : https://prove2.me/theorems/6adbbbc9-ceec-5b0e-9081-fc40d96d18ff
-- title:
--   P2 M Formalism Fourier Decay Alt P Wirtinger Operators Levi Exponential cast M mul  9a5ca6f6d021: P2 M Formalism Fourier Decay Alt P Wirtinger Operators Levi Exponential cast M mul  9a5ca6f6d021
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Wirtinger Operators Levi Exponential cast M mul  9a5ca6f6d021 construction uses the P2 M Formalism Fourier Decay Alt P Wirtinger Operators Levi Exponential cast M mul  9a5ca6f6d021 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianPartLevi.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianPartLevi.lean#L14-L16

import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_3e.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockTwoApply
import Definitions.hex_8b.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SandwichApply
import Definitions.hex_17.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianPartLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WirtingerOperators Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates

theorem P2M_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_castM_mul__9a5ca6f6d021 {k a b : ℕ} (h : a = b) (g g' : B.Mat k a) :
    D.castM h (g * g') = D.castM h g * D.castM h g' := by sorry

alias «Formalism».«FourierDecayAlt».«P».«WirtingerOperators».«LeviExponential».«castM_mul'» := P2M_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_castM_mul__9a5ca6f6d021
