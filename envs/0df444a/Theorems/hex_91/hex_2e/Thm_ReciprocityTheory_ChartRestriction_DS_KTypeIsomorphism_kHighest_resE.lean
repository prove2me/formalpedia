-- Prove2me | Theorems.hex_91.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_KTypeIsomorphism_kHighest_resE
-- name    : ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism.kHighest_resE
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T14:31:38.566172+00:00
-- url     : https://prove2.me/theorems/912ecaa6-29dc-5a09-a0b1-895a311e32af
-- title:
--   KType Isomorphism: k Highest res E
-- statement:
--   The KType Isomorphism construction uses the k Highest res E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/PropsEquivB.lean#L135-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/PropsEquivB.lean#L135-L143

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

theorem ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism.kHighest_resE {Λ : Fin n → ℝ} {w : M} (hwV : w ∈ V) (hw : IsKHWVec ε E Λ w) :
    KHighest ε (resE E V hst) Λ (⟨w, hwV⟩ : V) := by sorry
