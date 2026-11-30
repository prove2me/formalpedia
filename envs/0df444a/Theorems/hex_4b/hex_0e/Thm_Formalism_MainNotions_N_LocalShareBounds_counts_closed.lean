-- Prove2me | Theorems.hex_4b.hex_0e.Thm_Formalism_MainNotions_N_LocalShareBounds_counts_closed
-- name    : Formalism.MainNotions.N.LocalShareBounds.counts_closed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:57:42.610605+00:00
-- url     : https://prove2.me/theorems/4b0ee82f-0d84-51b1-902c-c2bd8e4d8064
-- title:
--   Local Share Bounds: counts closed
-- statement:
--   The Local Share Bounds construction uses the counts closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/ExplicitFormulaCounts/SqfCounts.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/ExplicitFormulaCounts/SqfCounts.lean#L43-L45

import Definitions.hex_13.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_StmtLocFOfCountsAll
import Definitions.hex_22.hex_d5.Def_Formalism_PeriodIntegrals_SqfRootsInj
import Definitions.hex_0c.hex_3c.Def_Formalism_PeriodIntegrals_SqfRootShift
import Definitions.hex_19.hex_57.Def_Formalism_PeriodIntegrals_SqfDivDeg
import Definitions.hex_fb.hex_90.Def_Formalism_PeriodIntegrals_SqfPrimeFactor
import Definitions.hex_18.hex_28.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SqfRootsInj
import Definitions.hex_15.hex_ad.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SqfRootShift
import Definitions.hex_02.hex_12.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SqfDivDeg
import Definitions.hex_38.hex_fb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PrimesDyadicRS
import Definitions.hex_3b.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarefreePrimeFactor_SqfPrimeFactorOf
import Definitions.hex_c7.hex_2a.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_SqfCounts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.LocalShareBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial

theorem Formalism.MainNotions.N.LocalShareBounds.counts_closed (D : D7) : Counts D := by sorry
