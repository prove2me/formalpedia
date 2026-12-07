-- Prove2me | Theorems.hex_79.hex_d0.Thm_GlobalTheory_SBBlocks_mem_SB_of_support_subset
-- name    : GlobalTheory.SBBlocks.mem_SB_of_support_subset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:54:40.013002+00:00
-- url     : https://prove2.me/theorems/79d0e164-c31b-57fc-95d0-fce6587e392e
-- title:
--   SBBlocks: mem SB of support subset
-- statement:
--   The SBBlocks construction uses the mem SB of support subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatSumSplitTensor.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatSumSplitTensor.lean#L16-L19

import Mathlib
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_48.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatSumSplitTensor
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.DblEval
noncomputable section
open GlobalTheory GlobalTheory.SBBlocks

theorem GlobalTheory.SBBlocks.mem_SB_of_support_subset {Z : Type} [TopologicalSpace Z] {f : Z → ℂ} {C : Set Z}
    (hf : IsLocallyConstant f) (hC : IsCompact C) (hs : Function.support f ⊆ C) : f ∈ SB Z := by sorry
