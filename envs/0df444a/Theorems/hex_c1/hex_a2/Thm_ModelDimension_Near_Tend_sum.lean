-- Prove2me | Theorems.hex_c1.hex_a2.Thm_ModelDimension_Near_Tend_sum
-- name    : ModelDimension.Near.Tend.sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:51:24.438436+00:00
-- url     : https://prove2.me/theorems/c1a222d1-623e-52c6-8cf8-e5da18a0dfea
-- title:
--   Tend: sum
-- statement:
--   The Tend construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsLeftInv.lean#L268-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsLeftInv.lean#L268-L275

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_e4.hex_f2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLeftInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open Formalism.L2.Pj Filter Topology
variable (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {K : Type} [Field K] [Algebra V K]
  [IsFractionRing V K] {S : Type} [CommRing S] (ψ : S →+* K)
variable {V ψ}

theorem ModelDimension.Near.Tend.sum {I : Type} (s : Finset I) {a : I → (S →+* K) → K} {b : I → K} (h : ∀ i, Tend V ψ (a i) (b i)) :
    Tend V ψ (fun ψ' => ∑ i ∈ s, a i ψ') (∑ i ∈ s, b i) := by sorry
