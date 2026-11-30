-- Prove2me | Theorems.hex_8d.hex_8d.Thm_P2M_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_d__apply_0d60e0d94af6
-- name    : P2M_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_d__apply_0d60e0d94af6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:53:11.276926+00:00
-- url     : https://prove2.me/theorems/8d8deaa9-143d-46c1-9fb1-c3bba55887fb
-- title:
--   P2 M Reciprocity Theory Chart Restriction TR Weyl sp d  apply 0d60e0d94af6: P2 M Reciprocity Theory Chart Restriction TR Weyl sp d  apply 0d60e0d94af6
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction TR Weyl sp d  apply 0d60e0d94af6 construction uses the P2 M Reciprocity Theory Chart Restriction TR Weyl sp d  apply 0d60e0d94af6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/SplitB.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/SplitB.lean#L111-L113

import Definitions.hex_21.hex_c1.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitA
import Definitions.hex_4a.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousRepresentations_DerivExistsAllPosStatement
import Definitions.hex_68.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_HasDerivAtRealOfComplex
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Definitions.hex_60.hex_9d.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset TensorProduct
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.TR ReciprocityTheory.ChartRestriction.TR.Weyl
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ} {ε : Fin n → Bool} {Λ1 : Fin (cnt ε true) → ℝ} {Λ2 : Fin (cnt ε false) → ℝ}

theorem P2M_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_d__apply_0d60e0d94af6 (T1 : KType (fun _ : Fin (cnt ε true) => true) Λ1)
    (T2 : KType (fun _ : Fin (cnt ε false) => true) Λ2) (X : Matrix (Fin n) (Fin n) ℂ) :
    sp_dτ T1 T2 X = mapL (T1.dτ (sp_sub ε true X)) 1 + mapL 1 (T2.dτ (sp_sub ε false X)) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«TR».«Weyl».«sp_dτ_apply» := P2M_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_d__apply_0d60e0d94af6
