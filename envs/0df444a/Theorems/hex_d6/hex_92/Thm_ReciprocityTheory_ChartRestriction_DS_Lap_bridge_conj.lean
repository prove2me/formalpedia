-- Prove2me | Theorems.hex_d6.hex_92.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_bridge_conj
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.bridge_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:45:31.148555+00:00
-- url     : https://prove2.me/theorems/d692d7ca-c4d5-5cfe-8c7a-66e461739f2d
-- title:
--   Lap: bridge conj
-- statement:
--   The Lap construction uses the bridge conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/FamilyGapImplicationHolds.lean#L17-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/FamilyGapImplicationHolds.lean#L17-L41

import Definitions.hex_10.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_GapBigLap
import Definitions.hex_68.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_CayleyIndep
import Definitions.hex_ae.hex_43.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_DSUniv
import Definitions.hex_f5.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_FamilyGapImplicationHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open scoped Matrix InnerProductSpace

theorem ReciprocityTheory.ChartRestriction.DS.Lap.bridge_conj (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (P : Mat k r)
    (hP : Formalism.MainNotions.S.IsCayleyU k r ε P) (g : Mat k r) (hg : g ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r)) :
    P * g * P⁻¹ ∈ Formalism.MainNotions.S.UJset ε ∧ P⁻¹ * (P * g * P⁻¹) * P = g := by sorry
