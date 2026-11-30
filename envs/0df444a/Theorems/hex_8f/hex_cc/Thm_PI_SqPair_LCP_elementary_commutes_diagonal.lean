-- Prove2me | Theorems.hex_8f.hex_cc.Thm_PI_SqPair_LCP_elementary_commutes_diagonal
-- name    : PI.SqPair.LCP.elementary_commutes_diagonal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T08:24:14.707+00:00
-- url     : https://prove2.me/theorems/8fccc469-3c2b-5aac-bc64-23f3186d6237
-- title:
--   LCP: elementary commutes diagonal
-- statement:
--   The LCP construction uses the elementary commutes diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalCartanPairs/FiniteAdeleIdempotentOfFMulSelf.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalCartanPairs/FiniteAdeleIdempotentOfFMulSelf.lean#L21-L23

import Mathlib
import Definitions.hex_53.hex_49.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalCartanPairs_PiNonunit
import Definitions.hex_48.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalCartanPairs_FiniteAdeleIdempotentOfFMulSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.SqPair PI.SqPair.LCP
variable {R : Type} [CommRing R] [StarRing R]

theorem PI.SqPair.LCP.elementary_commutes_diagonal (d : Fin 2 → R) :
    (e0 : Matrix (Fin 2) (Fin 2) R) * diagonal d = diagonal d * e0 := by sorry
