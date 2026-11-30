-- Prove2me | Theorems.hex_a3.hex_56.Thm_ReciprocityTheory_ChartRestriction_DS_KTypeIsomorphism_actM_coe
-- name    : ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism.actM_coe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T14:31:42.718262+00:00
-- url     : https://prove2.me/theorems/a3561f2c-435a-571e-9b82-efc727f420b0
-- title:
--   KType Isomorphism: act M coe
-- statement:
--   The KType Isomorphism construction uses the act M coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/PropsEquivB.lean#L173-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/PropsEquivB.lean#L173-L179

import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_60.hex_55.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueA
import Definitions.hex_95.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Taylor
import Definitions.hex_f6.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsEquivB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
open Formalism.REAL
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
variable {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M} {hst : IsKStableSub ε E V}

theorem ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism.actM_coe {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : inK ε Z) (v : V) :
    actM E Z (v : M) = ((resZ E V hst Z v : V) : M) := by sorry
