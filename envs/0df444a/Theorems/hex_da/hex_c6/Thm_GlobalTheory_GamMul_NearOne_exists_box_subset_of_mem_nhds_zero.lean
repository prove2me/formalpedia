-- Prove2me | Theorems.hex_da.hex_c6.Thm_GlobalTheory_GamMul_NearOne_exists_box_subset_of_mem_nhds_zero
-- name    : GlobalTheory.GamMul.NearOne.exists_box_subset_of_mem_nhds_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:50:14.118146+00:00
-- url     : https://prove2.me/theorems/dac6a622-cde9-5ec7-aa50-901d21ea051f
-- title:
--   Near One: exists box subset of mem nhds zero
-- statement:
--   The Near One construction uses the exists box subset of mem nhds zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoxSubsetOfMemNhdsZero.lean#L18-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoxSubsetOfMemNhdsZero.lean#L18-L56

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_04.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoxSubsetOfMemNhdsZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.NearOne
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.GamMul.NearOne.exists_box_subset_of_mem_nhds_zero {p q : ℕ} {S : Set (Matrix (Fin p) (Fin q) k)} (hS : S ∈ nhds 0) :
    ∃ d : kˣ, valuation k (d : k) ≤ 1 ∧ box p q d ⊆ S := by sorry
