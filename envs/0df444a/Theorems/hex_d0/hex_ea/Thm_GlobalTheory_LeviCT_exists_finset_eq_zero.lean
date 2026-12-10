-- Prove2me | Theorems.hex_d0.hex_ea.Thm_GlobalTheory_LeviCT_exists_finset_eq_zero
-- name    : GlobalTheory.LeviCT.exists_finset_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T15:23:53.690072+00:00
-- url     : https://prove2.me/theorems/d0eaf8db-d4e4-554b-b3d6-a8840acb6607
-- title:
--   Levi CT: exists finset eq zero
-- statement:
--   The Levi CT construction uses the exists finset eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalAutomorphicFormsGL.lean#L12-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalAutomorphicFormsGL.lean#L12-L28

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_cc.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFormsGlOfOpenLevelStatement
import Definitions.hex_80.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFormsGlOfOpenLevelInductionStatement
import Definitions.hex_0f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalAutomorphicFormsGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.LeviCT

theorem GlobalTheory.LeviCT.exists_finset_eq_zero {K : Type} (V : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ V] :
    ∃ s : Finset K, ∀ w ∈ V, (∀ k ∈ s, w k = 0) → w = 0 := by sorry
