-- Prove2me | Theorems.hex_af.hex_cb.Thm_Formalism_L2_DIV_path_height_bound
-- name    : Formalism.L2.DIV.path_height_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:14:45.034829+00:00
-- url     : https://prove2.me/theorems/afcb8515-1d4b-5ab9-862b-4a970df2e18a
-- title:
--   DIV: path height bound
-- statement:
--   The DIV construction uses the path height bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/JetBounds/JetBoundsProofs/NormInvNatCastLeOfDvd.lean#L48-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/JetBounds/JetBoundsProofs/NormInvNatCastLeOfDvd.lean#L48-L102

import Definitions.hex_c0.hex_be.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_Statement
import Definitions.hex_8f.hex_d2.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormInvNatCastLeOfDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.DworkPowerSeriesWeights Formalism.DworkPowerSeriesWeights.OddLevelGainBounds Formalism.IncomingBounds

theorem Formalism.L2.DIV.path_height_bound : PathBound := by sorry
