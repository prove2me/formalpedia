-- Prove2me | Theorems.hex_6c.hex_74.Thm_Formalism_MainNotions_BridgeLemma_basic_scale_inequalities
-- name    : Formalism.MainNotions.BridgeLemma.basic_scale_inequalities
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:55:50.945452+00:00
-- url     : https://prove2.me/theorems/6c74b616-7640-50aa-846a-e7fea53669a7
-- title:
--   Bridge Lemma: basic scale inequalities
-- statement:
--   The Bridge Lemma construction uses the basic scale inequalities property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ShiftedParametersOfDifferingLetters.lean#L544-L574
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ShiftedParametersOfDifferingLetters.lean#L544-L574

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

theorem Formalism.MainNotions.BridgeLemma.basic_scale_inequalities (k m f L C' CG CN : ℝ) (hm : 2 ≤ m) (hf : 2 ≤ f) (hL : 1 < L) (a1 : 8 * CG ≤ C')
    (a2 : C' * m ^ 5 * f * L ≤ k) (hCG1 : 1 ≤ CG) (hCGN : CN + 1 ≤ CG) :
    64 * L ≤ m ^ 5 * f * L ∧ 8 * (m ^ 5 * f * L) ≤ k ∧ CN * (m ^ 5 * f * L) ≤ k / 8 ∧ m ≤ m ^ 5 * f * L := by sorry
