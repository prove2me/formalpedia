-- Prove2me | Theorems.hex_87.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_prod_local_factors_le
-- name    : Formalism.MainNotions.BridgeLemma.prod_local_factors_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:03:32.233016+00:00
-- url     : https://prove2.me/theorems/87dc723c-fb62-46c8-98e3-4d6a30a33d74
-- title:
--   Bridge Lemma: prod local factors le
-- statement:
--   The Bridge Lemma construction uses the prod local factors le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ShiftedParametersOfDifferingLetters.lean#L665-L714
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ShiftedParametersOfDifferingLetters.lean#L665-L714

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryVolumeMass NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.BridgeLemma.prod_local_factors_le (k L b g0 g1 : ℝ) (fn : ℕ) (hb : b = Real.exp L) (h12 : 12 ≤ b) (hk : 1 ≤ k) (hfk : (fn : ℝ) ≤ k)
    (a12 : (k * b) ^ 8 ≤ g0) (a14 : (k * b) ^ 8 ≤ g1) :
    ((1 + 3 / g0) * (1 + 3 / g1)) ^ fn ≤ 1 + Real.exp (-(7 * L)) := by sorry
