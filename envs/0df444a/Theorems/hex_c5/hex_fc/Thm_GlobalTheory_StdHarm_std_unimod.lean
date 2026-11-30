-- Prove2me | Theorems.hex_c5.hex_fc.Thm_GlobalTheory_StdHarm_std_unimod
-- name    : GlobalTheory.StdHarm.std_unimod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:11:07.244141+00:00
-- url     : https://prove2.me/theorems/c5fcff81-6ef2-5265-9578-73184b7e3fea
-- title:
--   Std Harm: std unimod
-- statement:
--   The Std Harm construction uses the std unimod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/HarmAMemSpanShort.lean#L35-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/HarmAMemSpanShort.lean#L35-L51

import Mathlib
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyUnimodularStatement
import Definitions.hex_eb.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmAMemSpanShort
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.StdHarm
open MvPolynomial
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]

theorem GlobalTheory.StdHarm.std_unimod (n : ℕ) : (⟨stdLat E n⟩ : GenLat E n).Unimod := by sorry
