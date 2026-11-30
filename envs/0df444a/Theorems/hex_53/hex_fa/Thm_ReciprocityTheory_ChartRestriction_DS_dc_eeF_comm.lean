-- Prove2me | Theorems.hex_53.hex_fa.Thm_ReciprocityTheory_ChartRestriction_DS_dc_eeF_comm
-- name    : ReciprocityTheory.ChartRestriction.DS.dc_eeF_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:30:38.191527+00:00
-- url     : https://prove2.me/theorems/53fa4a7e-527a-52cb-97e3-19308cee08a6
-- title:
--   DS: dc ee F comm
-- statement:
--   The DS construction uses the dc ee F comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/DecompC.lean#L64-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/DecompC.lean#L64-L69

import Definitions.hex_73.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DecompB
import Definitions.hex_d4.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcAevalIntertwine
import Definitions.hex_5d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DecompC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.dc_eeF_comm {M : Type*} [AddCommGroup M] [Module ℂ M] {E : Fin n → Fin n → Module.End ℂ M}
    (hE : IsGlRep E) (dual : Bool) (a b : Fin n) (y : Fin n → M) :
    tensF dual E a b (eeF dual E y) = eeF dual E (tensF dual E a b y) := by sorry
