-- Prove2me | Theorems.hex_c1.hex_18.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_zfull_mul
-- name    : Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.zfull_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:27:22.021432+00:00
-- url     : https://prove2.me/theorems/c11858a3-ba8f-5143-b053-f299ba31cbcf
-- title:
--   Levi Exponential: zfull mul
-- statement:
--   The Levi Exponential construction uses the zfull mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianPartLevi.lean#L78-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianPartLevi.lean#L78-L82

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

theorem Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.zfull_mul {j : ℕ} (Z E : MJ j) (τ : ℂ) :
    zfull Z τ * U.blk2 E 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) = zfull (Z * E) τ := by sorry
