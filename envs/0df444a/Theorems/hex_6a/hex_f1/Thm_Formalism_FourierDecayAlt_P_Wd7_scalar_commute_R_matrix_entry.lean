-- Prove2me | Theorems.hex_6a.hex_f1.Thm_Formalism_FourierDecayAlt_P_Wd7_scalar_commute_R_matrix_entry
-- name    : Formalism.FourierDecayAlt.P.Wd7.scalar_commute_R_matrix_entry
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:46:33.624291+00:00
-- url     : https://prove2.me/theorems/6af1de91-f5fa-4820-902a-a7db7a730d84
-- title:
--   Wd7: scalar commute R matrix entry
-- statement:
--   The Wd7 construction uses the scalar commute R matrix entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ScalarCommuteTransposedRMatrixEntry.lean#L504-L513
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ScalarCommuteTransposedRMatrixEntry.lean#L504-L513

import Definitions.hex_b5.hex_47.Def_Formalism_HermitianCurvature_StatementWd
import Definitions.hex_9c.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EntryCommuteTransposedRMatrix
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Wd7
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.W Formalism.FourierDecayAlt.Wd
variable {K A S : Type} [Field K] [StarRing K] [Ring A] [StarRing A] [Algebra K A] [StarModule K A]
  [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P.Wd7.scalar_commute_R_matrix_entry (a : S) (D : K) (z : A) (i j : Fin 2) :
    Commute (io z : SlopeTestRemainingChoices S A) (Rh0 a D i j) := by sorry
