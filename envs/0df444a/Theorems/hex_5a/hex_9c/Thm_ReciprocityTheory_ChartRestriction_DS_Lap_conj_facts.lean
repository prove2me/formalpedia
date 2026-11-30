-- Prove2me | Theorems.hex_5a.hex_9c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_conj_facts
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.conj_facts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:46:09.973611+00:00
-- url     : https://prove2.me/theorems/5a9ce7f1-1890-5e7c-b241-9aabe72702af
-- title:
--   Lap: conj facts
-- statement:
--   The Lap construction uses the conj facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/ContinuousBlkWConj.lean#L206-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/ContinuousBlkWConj.lean#L206-L243

import Definitions.hex_66.hex_46.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_BesselIntegralSquareIntegrable
import Definitions.hex_77.hex_ab.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_UHMulInv
import Definitions.hex_bf.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulVecFixOfSupp
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap

theorem ReciprocityTheory.ChartRestriction.DS.Lap.conj_facts {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} (hT : 0 < Formalism.QuantumDeterminants.Tz k r z) {g : Mat k r}
    (hg : Formalism.MainNotions.S.IsFrameW k r z g) {x : Mat k r} (hx : x ∈ Formalism.QuantumDeterminants.UWset k r z) :
    g⁻¹ * x * g ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r) ∧
      ∀ j : Fin (2 * r + k + 1), ¬(r ≤ j.val ∧ j.val < r + k) →
        (g⁻¹ * x * g) *ᵥ Formalism.QuantumDeterminants.bvec j = Formalism.QuantumDeterminants.bvec j := by sorry
