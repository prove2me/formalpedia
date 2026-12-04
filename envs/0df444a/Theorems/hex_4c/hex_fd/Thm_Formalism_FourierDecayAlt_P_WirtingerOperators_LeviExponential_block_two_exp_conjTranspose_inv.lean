-- Prove2me | Theorems.hex_4c.hex_fd.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_block_two_exp_conjTranspose_inv
-- name    : Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.block_two_exp_conjTranspose_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:23:12.137527+00:00
-- url     : https://prove2.me/theorems/4cfdcfd8-df3b-5752-9da4-f272cb7fa0a3
-- title:
--   Levi Exponential: block two exp conj Transpose inv
-- statement:
--   The Levi Exponential construction uses the block two exp conj Transpose inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianPartLevi.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianPartLevi.lean#L57-L64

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

theorem Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.block_two_exp_conjTranspose_inv {j : ℕ} (y : MJ j) :
    (U.blk2 (NormedSpace.exp y) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ⁻¹ = U.blk2 (NormedSpace.exp (-yᴴ)) 0 0 1 := by sorry
