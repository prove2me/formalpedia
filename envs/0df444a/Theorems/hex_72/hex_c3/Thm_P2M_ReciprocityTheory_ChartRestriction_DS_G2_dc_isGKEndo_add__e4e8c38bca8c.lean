-- Prove2me | Theorems.hex_72.hex_c3.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_G2_dc_isGKEndo_add__e4e8c38bca8c
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_G2_dc_isGKEndo_add__e4e8c38bca8c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:50:43.81288+00:00
-- url     : https://prove2.me/theorems/72c3d65b-250a-5f48-89b7-7f08d402f369
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS G2 dc is GKEndo add  e4e8c38bca8c: P2 M Reciprocity Theory Chart Restriction DS G2 dc is GKEndo add  e4e8c38bca8c
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS G2 dc is GKEndo add  e4e8c38bca8c construction uses the P2 M Reciprocity Theory Chart Restriction DS G2 dc is GKEndo add  e4e8c38bca8c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/ExceptionalGroupG2/TensorProductsG2/DecompB.lean#L93-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/ExceptionalGroupG2/TensorProductsG2/DecompB.lean#L93-L101

import Definitions.hex_b2.hex_1e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_Unitarize
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_4b.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CasimirGapAtNoncompactWeight
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_7c.hex_d6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DecompA
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_c5.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_AnyDec
import Definitions.hex_9f.hex_ff.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataGenSubIrred
import Definitions.hex_5c.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_HasGelfandCharSigLam
import Definitions.hex_59.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_DecompB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
  {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {E : Fin n → Fin n → Module.End ℂ D}
  {S : Submodule ℂ D} {dual : Bool}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_G2_dc_isGKEndo_add__e4e8c38bca8c {A B : Module.End ℂ (Fin n → D)} (hA : IsGKEndo dual ε σ E S A)
    (hB : IsGKEndo dual ε σ E S B) : IsGKEndo dual ε σ E S (A + B) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«G2».«dc_isGKEndo_add'» := P2M_ReciprocityTheory_ChartRestriction_DS_G2_dc_isGKEndo_add__e4e8c38bca8c
