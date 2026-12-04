-- Prove2me | Theorems.hex_a8.hex_4e.Thm_GlobalTheory_LeviCut_mem_range_map_of_flat
-- name    : GlobalTheory.LeviCut.mem_range_map_of_flat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:29:31.691487+00:00
-- url     : https://prove2.me/theorems/a84e446c-c2de-533d-ace9-45a9c0b0c563
-- title:
--   Levi Cut: mem range map of flat
-- statement:
--   The Levi Cut construction uses the mem range map of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylRestrictionLatticeTensorOfSubstitutionSt.lean#L11-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylRestrictionLatticeTensorOfSubstitutionSt.lean#L11-L26

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_fb.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylRestrictionLatticeTensorOfSubstitutionSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut

theorem GlobalTheory.LeviCut.mem_range_map_of_flat {M1 M2 : Type} [AddCommGroup M1] [AddCommGroup M2]
    (N1 : Submodule ℤ M1) (N2 : Submodule ℤ M2) [Module.Flat ℤ (M2 ⧸ N2)] (z : M1 ⊗[ℤ] M2)
    (h1 : z ∈ LinearMap.range (LinearMap.lTensor M1 N2.subtype))
    (h2 : z ∈ LinearMap.range (LinearMap.rTensor M2 N1.subtype)) :
    z ∈ LinearMap.range (TensorProduct.map N1.subtype N2.subtype) := by sorry
