-- Prove2me | Theorems.hex_c2.hex_73.Thm_Formalism_MainNotions_BridgeLemma_separation_numerics
-- name    : Formalism.MainNotions.BridgeLemma.separation_numerics
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:00:39.258912+00:00
-- url     : https://prove2.me/theorems/c273a76a-8618-51d2-be25-b920b433db5d
-- title:
--   Bridge Lemma: separation numerics
-- statement:
--   The Bridge Lemma construction uses the separation numerics property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ShiftedParametersOfDifferingLetters.lean#L716-L771
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ShiftedParametersOfDifferingLetters.lean#L716-L771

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

theorem Formalism.MainNotions.BridgeLemma.separation_numerics (k m f L r N Cl Del CA : ℝ) (hm : 2 ≤ m) (hf : 2 ≤ f) (hL : 1 < L) (hCl : 2 < Cl) (hCA : 0 < CA)
    (hm4f : m ^ 4 ≤ f) (hrm : 2 * r + 2 = m) (hN : N = 4 * 5 * (r + 1)) (a20 : (k * f * L) ^ Cl ≤ Del)
    (hk1 : 2 * (1030 * CA + 3) ≤ k) (hk2 : 3000 ≤ k) :
    CA * (k * N * (r + 1) ^ 2 + N ^ 2 * (r + 1) ^ 2 + N ^ 3) ≤ Del / 2 - 5 / 2 ∧ N ^ 3 ≤ Del / 2 := by sorry
