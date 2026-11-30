-- Prove2me | Theorems.hex_8c.hex_02.Thm_GlobalTheory_Survey_CongruenceBoundParameters_window_pos
-- name    : GlobalTheory.Survey.CongruenceBoundParameters.window_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:52:55.020167+00:00
-- url     : https://prove2.me/theorems/8c025529-b94e-58ab-b6aa-08e9a0c81b5d
-- title:
--   Congruence Bound Parameters: window pos
-- statement:
--   The Congruence Bound Parameters construction uses the window pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/CongruenceBoundParameters.lean#L13-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/CongruenceBoundParameters.lean#L13-L49

import Mathlib
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_d7.hex_92.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CongruenceBoundParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory.IndefiniteRowSideFullHecke.BaseSizes
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.CongruenceBoundParameters

theorem GlobalTheory.Survey.CongruenceBoundParameters.window_pos {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) (W : ℝ) (hW : W ∈ baseSizes L) (n : ℤ)
    (hn : n ∈ window L W) : 0 < n := by sorry
