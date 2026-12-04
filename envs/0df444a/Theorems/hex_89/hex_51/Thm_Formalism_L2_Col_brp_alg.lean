-- Prove2me | Theorems.hex_89.hex_51.Thm_Formalism_L2_Col_brp_alg
-- name    : Formalism.L2.Col.brp_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:51:42.288245+00:00
-- url     : https://prove2.me/theorems/89511e48-e576-5a9d-a6cd-1edabbd3b39e
-- title:
--   Col: brp alg
-- statement:
--   The Col construction uses the brp alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpColLatOneSpan.lean#L165-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpColLatOneSpan.lean#L165-L172

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_45.hex_e0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ImageLcv
import Definitions.hex_94.hex_8d.Def_Formalism_LocalToGlobal_Columns_BrpColLatOneSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HN Formalism.HermitianLatticesTheory
variable (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]

theorem Formalism.L2.Col.brp_alg (I F0 F1 F k D n : ℝ) (hD : 0 < D) (hn : 0 < n) (h : n * F1 = n * F0 + (k * D) * F) :
    -(I + 2 * F1) / D = k * (-(0 + 2 * F) / n) + -(I + 2 * F0) / D := by sorry
