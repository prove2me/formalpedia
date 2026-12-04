-- Prove2me | Theorems.hex_ad.hex_29.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_exp_block_two_diagonal
-- name    : Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.exp_block_two_diagonal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:22:50.624077+00:00
-- url     : https://prove2.me/theorems/ad29534d-0234-5224-a730-76aa7f27005a
-- title:
--   Levi Exponential: exp block two diagonal
-- statement:
--   The Levi Exponential construction uses the exp block two diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianPartLevi.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianPartLevi.lean#L33-L36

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

theorem Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.exp_block_two_diagonal {p s : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) (Dd : Matrix (Fin s) (Fin s) ℂ) :
    NormedSpace.exp (U.blk2 A 0 0 Dd) = U.blk2 (NormedSpace.exp A) 0 0 (NormedSpace.exp Dd) := by sorry
