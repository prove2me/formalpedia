-- Prove2me | Theorems.hex_7d.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_OmegaPQAux_gToLieL_bij
-- name    : ReciprocityTheory.ChartRestriction.DS.OmegaPQAux.gToLieL_bij
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:53:05.935718+00:00
-- url     : https://prove2.me/theorems/7d8128e0-0da3-53fc-a86f-f2417bfd9937
-- title:
--   Omega PQAux: g To Lie L bij
-- statement:
--   The Omega PQAux construction uses the g To Lie L bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaPQ.lean#L46-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaPQ.lean#L46-L65

import Definitions.hex_40.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_DensOn
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_57.hex_80.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaPQB
import Definitions.hex_c6.hex_bc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaPQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
variable {P Q : ℕ}
open ReciprocityTheory.ChartRestriction.DS.OmegaPQAux

theorem ReciprocityTheory.ChartRestriction.DS.OmegaPQAux.gToLieL_bij (e : Fin P ⊕ Fin Q ≃ Fin n) {ε : Fin n → Bool}
    (he1 : ∀ i, ε (e (Sum.inl i)) = true) (he2 : ∀ j, ε (e (Sum.inr j)) = false) :
    Function.Bijective (gToLieL e he1 he2) := by sorry
