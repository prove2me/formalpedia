-- Prove2me | Theorems.hex_8f.hex_6e.Thm_Formalism_MainNotions_BridgeLemma_off_diagonal_numerics
-- name    : Formalism.MainNotions.BridgeLemma.off_diagonal_numerics
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:58:26.094129+00:00
-- url     : https://prove2.me/theorems/8f6e771d-0396-5e34-bf56-6d1efcdb1ea5
-- title:
--   Bridge Lemma: off diagonal numerics
-- statement:
--   The Bridge Lemma construction uses the off diagonal numerics property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ShiftedParametersOfDifferingLetters.lean#L504-L532
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ShiftedParametersOfDifferingLetters.lean#L504-L532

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

theorem Formalism.MainNotions.BridgeLemma.off_diagonal_numerics (F E e A δ CA η : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hF0 : 0 ≤ F) (hF : F ≤ 1 + δ) (hE0 : 0 ≤ E)
    (hE : E ≤ δ) (he : e ≤ δ) (hA : A ≤ δ ^ 3) (hCA : 0 ≤ CA) (hη : (13 + 8 * CA) * δ ≤ η) :
    (1 + δ) * (F * E + (1 + CA * δ) * (1 + e) * F) + (1 + 1 / δ) * A ≤ 1 + η := by sorry
