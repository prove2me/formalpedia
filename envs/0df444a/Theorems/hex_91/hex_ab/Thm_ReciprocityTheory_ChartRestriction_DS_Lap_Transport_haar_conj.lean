-- Prove2me | Theorems.hex_91.hex_ab.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Transport_haar_conj
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Transport.haar_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:09:33.997142+00:00
-- url     : https://prove2.me/theorems/91ab509e-58cf-5d25-bc68-46807200e4d6
-- title:
--   Transport: haar conj
-- statement:
--   The Transport construction uses the haar conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/Transport.lean#L194-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/Transport.lean#L194-L229

import Definitions.hex_90.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_EquivariantL2Space
import Definitions.hex_9a.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Unique
import Definitions.hex_39.hex_70.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ToMKMulInv
import Definitions.hex_2e.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportGeo
import Definitions.hex_b8.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JHaarSF
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_cd.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_Transport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace NNReal ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open Formalism.QuantumDeterminants
open ReciprocityTheory.ChartRestriction.DS.Lap.Transport

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Transport.haar_conj {k r : ℕ} {S S' : Set (Mat k r)} {a : Mat k r} (ha : IsUnit a.det)
    (hSS : ∀ h, h ∈ S ↔ a * h * a⁻¹ ∈ S') {μ : Measure (Mt k r)} (hμ : Formalism.MainNotions.S.IsHaarOn S μ) :
    Formalism.MainNotions.S.IsHaarOn S' (Measure.map (conjM a) μ) := by sorry
