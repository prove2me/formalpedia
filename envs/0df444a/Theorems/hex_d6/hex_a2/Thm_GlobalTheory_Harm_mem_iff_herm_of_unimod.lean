-- Prove2me | Theorems.hex_d6.hex_a2.Thm_GlobalTheory_Harm_mem_iff_herm_of_unimod
-- name    : GlobalTheory.Harm.mem_iff_herm_of_unimod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:57:05.758264+00:00
-- url     : https://prove2.me/theorems/d6a2df12-e9b4-5559-ab4e-9ecea8531142
-- title:
--   Harm: mem iff herm of unimod
-- statement:
--   The Harm construction uses the mem iff herm of unimod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsShortHarmonicFamilyUnimodular.lean#L18-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsShortHarmonicFamilyUnimodular.lean#L18-L38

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

theorem GlobalTheory.Harm.mem_iff_herm_of_unimod {n : ℕ} {Λ : GenLat E n} (h : Λ.Unimod) (x : Fin n → E) :
    x ∈ Λ.La ↔ ∀ y ∈ Λ.La, IsIntegral ℤ (FD.herm 1 x y) := by sorry
