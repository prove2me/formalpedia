-- Prove2me | Theorems.hex_54.hex_a4.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_HpkMatrixVectorIdentities_uh_inv
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.S0.HpkMatrixVectorIdentities.uh_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:31:49.848263+00:00
-- url     : https://prove2.me/theorems/54a4b2a6-9723-5615-99da-7027b73982f3
-- title:
--   Hpk Matrix Vector Identities: uh inv
-- statement:
--   The Hpk Matrix Vector Identities construction uses the uh inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/SquareIntegrableSiegelDomain.lean#L80-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/SquareIntegrableSiegelDomain.lean#L80-L89

import Definitions.hex_66.hex_46.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_BesselIntegralSquareIntegrable
import Definitions.hex_db.hex_75.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_MuSHaar
import Definitions.hex_3e.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_SquareIntegrableSiegelDomain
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
open scoped InnerProductSpace ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.HpkMatrixVectorIdentities
open Formalism.QuantumDeterminants

theorem ReciprocityTheory.ChartRestriction.DS.Lap.S0.HpkMatrixVectorIdentities.uh_inv {k r : ℕ} {a : Mat k r} (ha : a ∈ UH (Hpk k r)) : a⁻¹ ∈ UH (Hpk k r) := by sorry
