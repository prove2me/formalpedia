-- Prove2me | Theorems.hex_d7.hex_75.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_tens_uniq
-- name    : ReciprocityTheory.ChartRestriction.TR.Weyl.sp_tens_uniq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:10:54.801133+00:00
-- url     : https://prove2.me/theorems/d77579a7-907f-538d-8253-dbfd307c98e1
-- title:
--   Weyl: sp tens uniq
-- statement:
--   The Weyl construction uses the sp tens uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/SpBlkSurj.lean#L56-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/SpBlkSurj.lean#L56-L69

import Definitions.hex_81.hex_66.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_Statement
import Definitions.hex_b0.hex_7e.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitD
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_a6.hex_d2.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SpBlkSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.TR ReciprocityTheory.ChartRestriction.TR.Weyl
open ReciprocityTheory.ChartRestriction.DS.S7
open Matrix TensorProduct ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ} {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.TR.Weyl.sp_tens_uniq {Λ1 : Fin (cnt ε true) → ℝ} {Λ2 : Fin (cnt ε false) → ℝ}
    (T1 : KType (fun _ : Fin (cnt ε true) => true) Λ1) (T2 : KType (fun _ : Fin (cnt ε false) => true) Λ2)
    (μ : Fin n → ℝ) (y : (sp_rep T1 T2).V) (hy : y ≠ 0)
    (h : Formalism.REAL.KHighest ε (sp_rep T1 T2).units μ y) : ∃ c : ℂ, y = c • (T1.w ⊗ₜ[ℂ] T2.w) := by sorry
