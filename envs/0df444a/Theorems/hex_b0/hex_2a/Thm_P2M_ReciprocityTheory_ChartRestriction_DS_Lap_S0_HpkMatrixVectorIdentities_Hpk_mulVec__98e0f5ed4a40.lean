-- Prove2me | Theorems.hex_b0.hex_2a.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_HpkMatrixVectorIdentities_Hpk_mulVec__98e0f5ed4a40
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_HpkMatrixVectorIdentities_Hpk_mulVec__98e0f5ed4a40
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:39:59.982737+00:00
-- url     : https://prove2.me/theorems/b02a698b-9915-51d6-b3c8-408d3278b08b
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap S0 Hpk Matrix Vector Identities Hpk mul Vec  98e0f5ed4a40: P2 M Reciprocity Theory Chart Restriction DS Lap S0 Hpk Matrix Vector Identities Hpk mul Vec
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap S0 Hpk Matrix Vector Identities Hpk mul Vec  98e0f5ed4a40 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap S0 Hpk Matrix Vector Identities Hpk mul Vec  98e0f5ed4a40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/SquareIntegrableSiegelDomain.lean#L31-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/SquareIntegrableSiegelDomain.lean#L31-L49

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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_HpkMatrixVectorIdentities_Hpk_mulVec__98e0f5ed4a40 (k r : ℕ) (v : Fin (2 * r + k + 1) → ℂ) (i : Fin (2 * r + k + 1)) :
    (Hpk k r *ᵥ v) i = if i.val < r ∨ r + k < i.val then v ⟨2 * r + k - i.val, by omega⟩
      else if i.val = r + k then -v i else v i := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«S0».«HpkMatrixVectorIdentities».«Hpk_mulVec'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_HpkMatrixVectorIdentities_Hpk_mulVec__98e0f5ed4a40
