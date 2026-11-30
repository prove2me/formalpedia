-- Prove2me | Theorems.hex_61.hex_9b.Thm_GlobalTheory_Harm_log_le_of_le_of_log_le
-- name    : GlobalTheory.Harm.log_le_of_le_of_log_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:57:07.078442+00:00
-- url     : https://prove2.me/theorems/619baeef-478a-5236-985d-68adcc182ec4
-- title:
--   Harm: log le of le of log le
-- statement:
--   The Harm construction uses the log le of le of log le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsShortHarmonicFamilyUnimodular.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsShortHarmonicFamilyUnimodular.lean#L87-L92

import Mathlib
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_b8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyFewColumnsLinear
import Definitions.hex_07.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogShortFamilyNumbersLe
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Definitions.hex_76.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.Harm
open MvPolynomial
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.Harm.log_le_of_le_of_log_le {x y B : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : Real.log y ≤ B)
    (hB : 0 ≤ B) : Real.log x ≤ B := by sorry
