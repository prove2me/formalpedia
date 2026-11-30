-- Prove2me | Theorems.hex_be.hex_7b.Thm_Formalism_MainNotions_BridgeLemma_tsum_split_four
-- name    : Formalism.MainNotions.BridgeLemma.tsum_split_four
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:03:32.471129+00:00
-- url     : https://prove2.me/theorems/be7bc1ba-ac1e-5a7a-b901-b2a7aecd1c11
-- title:
--   Bridge Lemma: tsum split four
-- statement:
--   The Bridge Lemma construction uses the tsum split four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ShiftedParametersOfDifferingLetters.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ShiftedParametersOfDifferingLetters.lean#L57-L65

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
variable {T V : Type*} [NormedAddCommGroup V] [CompleteSpace V]

theorem Formalism.MainNotions.BridgeLemma.tsum_split_four (a : T → V) (ha : Summable a) (S1 S2 S3 S4 : Set T)
    (h : ∀ t, a t = S1.indicator a t + S2.indicator a t + S3.indicator a t + S4.indicator a t) :
    ∑' t, a t = ∑' t : S1, a t + ∑' t : S2, a t + ∑' t : S3, a t + ∑' t : S4, a t := by sorry
