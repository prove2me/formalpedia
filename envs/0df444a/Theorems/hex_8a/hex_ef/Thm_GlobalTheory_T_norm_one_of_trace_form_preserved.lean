-- Prove2me | Theorems.hex_8a.hex_ef.Thm_GlobalTheory_T_norm_one_of_trace_form_preserved
-- name    : GlobalTheory.T.norm_one_of_trace_form_preserved
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:09:55.257466+00:00
-- url     : https://prove2.me/theorems/8aef4cfb-9848-5bf3-a3e4-0cc05bea2702
-- title:
--   T: norm one of trace form preserved
-- statement:
--   The T construction uses the norm one of trace form preserved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormOneOfTraceFormPreservedStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormOneOfTraceFormPreservedStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b5.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneOfTraceFormPreserved
import Mathlib
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_41.hex_25.Def_Formalism_LocalToGlobal_ProjectiveLattices_FibreUniformisationLevelTwo
import Definitions.hex_4d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneOfTraceFormPreservedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_one_of_trace_form_preserved : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (hr : 0 < r) (ζ : E), (∀ u ∈ X.Λ, ∀ v ∈ X.Λ, Algebra.trace ℚ E (-X.ξ0 * (ζ * cc ζ * herm X.Gm u v)) = Algebra.trace ℚ E (-X.ξ0 * herm X.Gm u v)) → ζ * cc ζ = 1 := by sorry
