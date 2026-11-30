-- Prove2me | Theorems.hex_49.hex_7b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_capelli_whittaker_zero
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Capelli.capelli_whittaker_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T09:43:42.125799+00:00
-- url     : https://prove2.me/theorems/497bec30-272d-59de-89ef-cdcea5583b6d
-- title:
--   Capelli: capelli whittaker zero
-- statement:
--   The Capelli construction uses the capelli whittaker zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/CapelliIdentity/CapelliWhittakerZero.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/CapelliIdentity/CapelliWhittakerZero.lean#L43-L47

import Definitions.hex_d9.hex_2a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_RowCol
import Definitions.hex_b8.hex_1c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_CapelliWhittakerZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
open ReciprocityTheory.ChartRestriction.DS
variable {M R : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup R] [Module ℂ R]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Capelli.capelli_whittaker_zero (k : ℕ) (E : Fin (k + 1) → Fin (k + 1) → Module.End ℂ M)
    (D : Fin k → Fin k → Module.End ℂ R) (l : M →ₗ[ℂ] R) (x : ℂ)
    (hD : ∀ i j, l ∘ₗ E (Fin.castSucc i) (Fin.castSucc j) = D i j ∘ₗ l) :
    l ∘ₗ cminor E Fin.castSucc Fin.castSucc x = capelliC D x ∘ₗ l := by sorry
