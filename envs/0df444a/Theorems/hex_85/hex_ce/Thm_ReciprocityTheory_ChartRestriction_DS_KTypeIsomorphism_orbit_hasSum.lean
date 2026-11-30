-- Prove2me | Theorems.hex_85.hex_ce.Thm_ReciprocityTheory_ChartRestriction_DS_KTypeIsomorphism_orbit_hasSum
-- name    : ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism.orbit_hasSum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T14:31:38.435608+00:00
-- url     : https://prove2.me/theorems/85cec184-4881-5c6b-8339-0124da4553b7
-- title:
--   KType Isomorphism: orbit has Sum
-- statement:
--   The KType Isomorphism construction uses the orbit has Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/PropsEquivB.lean#L195-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/PropsEquivB.lean#L195-L213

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
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}

theorem ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism.orbit_hasSum (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) {V : Submodule ℂ D}
    (hVf : FiniteDimensional ℂ V) (hst : IsKStableSub ε E V) {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : inK ε Z)
    (v : V) :
    HasSum (fun m : ℕ => (((1 : ℝ) / (m.factorial : ℝ) : ℝ) : ℂ) • ((((resZ E V hst Z) ^ m) v : V) : H))
      (σ (NormedSpace.exp Z) ((v : D) : H)) := by sorry
