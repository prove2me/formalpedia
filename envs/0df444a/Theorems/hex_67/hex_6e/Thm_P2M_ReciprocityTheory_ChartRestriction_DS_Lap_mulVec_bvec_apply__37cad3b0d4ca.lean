-- Prove2me | Theorems.hex_67.hex_6e.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_mulVec_bvec_apply__37cad3b0d4ca
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_mulVec_bvec_apply__37cad3b0d4ca
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:20:48.145322+00:00
-- url     : https://prove2.me/theorems/676eacc2-6d17-5aba-807a-63c759998c2a
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap mul Vec bvec apply  37cad3b0d4ca: P2 M Reciprocity Theory Chart Restriction DS Lap mul Vec bvec apply  37cad3b0d4ca
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap mul Vec bvec apply  37cad3b0d4ca construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap mul Vec bvec apply  37cad3b0d4ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/ContinuousBlkWConj.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/ContinuousBlkWConj.lean#L35-L37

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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_mulVec_bvec_apply__37cad3b0d4ca {m : ℕ} (y : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    (y *ᵥ Formalism.QuantumDeterminants.bvec j) i = y i j := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«mulVec_bvec_apply'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_mulVec_bvec_apply__37cad3b0d4ca
