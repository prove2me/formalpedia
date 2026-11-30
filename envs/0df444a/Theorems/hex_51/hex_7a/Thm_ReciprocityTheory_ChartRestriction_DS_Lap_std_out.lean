-- Prove2me | Theorems.hex_51.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_std_out
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.std_out
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:42:55.960164+00:00
-- url     : https://prove2.me/theorems/517a9b25-2ad6-5c83-a8e8-55bde8cc3091
-- title:
--   Lap: std out
-- statement:
--   The Lap construction uses the std out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/ContinuousBlkWConj.lean#L94-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/ContinuousBlkWConj.lean#L94-L125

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.std_out {k r : ℕ} {y : Mat k r} (hy : y ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r))
    (hfix : ∀ j : Fin (2 * r + k + 1), ¬(r ≤ j.val ∧ j.val < r + k) → y *ᵥ Formalism.QuantumDeterminants.bvec j = Formalism.QuantumDeterminants.bvec j) :
    (∀ j : Fin (2 * r + k + 1), ¬(r ≤ j.val ∧ j.val < r + k) → ∀ i, y i j = if i = j then 1 else 0) ∧
      ∀ i : Fin (2 * r + k + 1), ¬(r ≤ i.val ∧ i.val < r + k) → ∀ j, y i j = if i = j then 1 else 0 := by sorry
