-- Prove2me | Theorems.hex_a0.hex_de.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_units_false
-- name    : ReciprocityTheory.ChartRestriction.TR.Weyl.sp_units_false
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:50:48.74713+00:00
-- url     : https://prove2.me/theorems/a0deaa2c-4ed1-54dd-97d0-db23241bc6cb
-- title:
--   Weyl: sp units false
-- statement:
--   The Weyl construction uses the sp units false property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/SplitB.lean#L149-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/SplitB.lean#L149-L155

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

theorem ReciprocityTheory.ChartRestriction.TR.Weyl.sp_units_false (T1 : KType (fun _ : Fin (cnt ε true) => true) Λ1)
    (T2 : KType (fun _ : Fin (cnt ε false) => true) Λ2) (r s : Fin (cnt ε false))
    (x : T1.V ⊗[ℂ] T2.V) :
    (sp_rep T1 T2).units (blk ε false r) (blk ε false s) x = TensorProduct.map LinearMap.id (kunits T2 r s) x := by sorry
