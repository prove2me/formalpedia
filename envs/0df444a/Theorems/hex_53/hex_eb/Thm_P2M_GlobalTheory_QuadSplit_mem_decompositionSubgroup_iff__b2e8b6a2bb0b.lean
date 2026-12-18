-- Prove2me | Theorems.hex_53.hex_eb.Thm_P2M_GlobalTheory_QuadSplit_mem_decompositionSubgroup_iff__b2e8b6a2bb0b
-- name    : P2M_GlobalTheory_QuadSplit_mem_decompositionSubgroup_iff__b2e8b6a2bb0b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T10:49:11.450083+00:00
-- url     : https://prove2.me/theorems/53eb8290-5086-539f-a039-a2b4f6ef0a12
-- title:
--   P2 M Global Theory Quad Split mem decomposition Subgroup iff  b2e8b6a2bb0b: P2 M Global Theory Quad Split mem decomposition Subgroup iff  b2e8b6a2bb0b
-- statement:
--   The P2 M Global Theory Quad Split mem decomposition Subgroup iff  b2e8b6a2bb0b construction uses the P2 M Global Theory Quad Split mem decomposition Subgroup iff  b2e8b6a2bb0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemDecompositionSubgroupIff.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemDecompositionSubgroupIff.lean#L13-L23

import Mathlib
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Statement
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_11.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmSubfieldsCompositumClosed
import Definitions.hex_05.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationPlacesCompatibleTower
import Definitions.hex_2a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDecompositionSubgroupIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual
open scoped Pointwise
open GlobalTheory GlobalTheory.QuadSplit

theorem P2M_GlobalTheory_QuadSplit_mem_decompositionSubgroup_iff__b2e8b6a2bb0b {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (A : ValuationSubring Ω)
    (g : Ω ≃ₐ[K] Ω) : g ∈ A.decompositionSubgroup K ↔ ∀ x, g x ∈ A ↔ x ∈ A := by sorry

alias «GlobalTheory».«QuadSplit».«mem_decompositionSubgroup_iff'» := P2M_GlobalTheory_QuadSplit_mem_decompositionSubgroup_iff__b2e8b6a2bb0b
