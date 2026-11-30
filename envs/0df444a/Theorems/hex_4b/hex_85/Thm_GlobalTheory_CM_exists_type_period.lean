-- Prove2me | Theorems.hex_4b.hex_85.Thm_GlobalTheory_CM_exists_type_period
-- name    : GlobalTheory.CM.exists_type_period
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:18:11.780892+00:00
-- url     : https://prove2.me/theorems/4b858cb0-81b7-48ba-ad33-82d855a26a6a
-- title:
--   CM: exists type period
-- statement:
--   The CM construction uses the exists type period property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/CMLattices/IsCyclotomicExtensionCyclotomicField28.lean#L58-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/CMLattices/IsCyclotomicExtensionCyclotomicField28.lean#L58-L69

import Mathlib
import Definitions.hex_57.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalRootReZeroImSq
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_76.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsCyclotomicExtensionCyclotomicField28
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Polynomial
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.CM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CM.exists_type_period (D : Datum H) : ∃ (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Pe : D.La →+ (Fin g → ℂ)),
    IsTypeFn H D.p D.q ty ∧ IsPeriod D ty Pe := by sorry
