-- Prove2me | Theorems.hex_51.hex_c6.Thm_Formalism_L2_S_Pv_Mom_explicit_gap_le_polynomial
-- name    : Formalism.L2.S.Pv.Mom.explicit_gap_le_polynomial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:02:02.880906+00:00
-- url     : https://prove2.me/theorems/51c6eb76-04fd-503d-822f-2630dfda1db3
-- title:
--   Mom: explicit gap le polynomial
-- statement:
--   The Mom construction uses the explicit gap le polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/MomTie.lean#L35-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/MomTie.lean#L35-L58

import Definitions.hex_d6.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurG
import Definitions.hex_97.hex_67.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NearParameterGap
import Definitions.hex_2a.hex_53.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyFormalDegreeLowerBound
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_b0.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.Mom
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge

theorem Formalism.L2.S.Pv.Mom.explicit_gap_le_polynomial (k r : ℕ) (hk : 1 ≤ k) : H0 k r ≤ 1000 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 8 := by sorry
