-- Prove2me | Theorems.hex_7f.hex_ad.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_dc_isGKEndo_mul__7068417c2fa6
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_dc_isGKEndo_mul__7068417c2fa6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:29:31.741167+00:00
-- url     : https://prove2.me/theorems/7fadd88e-1a6e-5945-8c8b-6e7e56e05234
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS dc is GKEndo mul  7068417c2fa6: P2 M Reciprocity Theory Chart Restriction DS dc is GKEndo mul  7068417c2fa6
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS dc is GKEndo mul  7068417c2fa6 construction uses the P2 M Reciprocity Theory Chart Restriction DS dc is GKEndo mul  7068417c2fa6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/DecompB.lean#L107-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/DecompB.lean#L107-L111

import Definitions.hex_75.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Unitarize
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_7c.hex_d6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DecompA
import Definitions.hex_73.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DecompB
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
  {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {E : Fin n → Fin n → Module.End ℂ D}
  {S : Submodule ℂ D} {dual : Bool}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_dc_isGKEndo_mul__7068417c2fa6 {A B : Module.End ℂ (Fin n → D)} (hA : IsGKEndo dual ε σ E S A)
    (hB : IsGKEndo dual ε σ E S B) : IsGKEndo dual ε σ E S (A * B) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«dc_isGKEndo_mul'» := P2M_ReciprocityTheory_ChartRestriction_DS_dc_isGKEndo_mul__7068417c2fa6
