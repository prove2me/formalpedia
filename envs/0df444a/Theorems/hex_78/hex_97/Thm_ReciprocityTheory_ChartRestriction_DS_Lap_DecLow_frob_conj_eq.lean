-- Prove2me | Theorems.hex_78.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_DecLow_frob_conj_eq
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.DecLow.frob_conj_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:44:36.309777+00:00
-- url     : https://prove2.me/theorems/7897a416-7807-5657-adbc-9b804e9654fe
-- title:
--   Dec Low: frob conj eq
-- statement:
--   The Dec Low construction uses the frob conj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/BesselVectors/DecLow.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/BesselVectors/DecLow.lean#L13-L16

import Definitions.hex_4c.hex_d3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RangeDatumEmbedding
import Definitions.hex_eb.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroTop
import Definitions.hex_87.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiFor
import Definitions.hex_b4.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecDeriv
import Definitions.hex_12.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportInt
import Definitions.hex_68.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_CayleyIndep
import Definitions.hex_a1.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_BesselVectors_DecLow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.DecLow

theorem ReciprocityTheory.ChartRestriction.DS.Lap.DecLow.frob_conj_eq {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {P : Mat k r} (hP : Formalism.MainNotions.S.IsCayleyU k r ε P)
    (g : Mat k r) : frob (P * g * P⁻¹) = Formalism.FourierDecayAlt.B.gN g := by sorry
