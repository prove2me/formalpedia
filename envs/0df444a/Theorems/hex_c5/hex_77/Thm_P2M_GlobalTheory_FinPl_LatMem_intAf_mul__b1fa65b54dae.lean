-- Prove2me | Theorems.hex_c5.hex_77.Thm_P2M_GlobalTheory_FinPl_LatMem_intAf_mul__b1fa65b54dae
-- name    : P2M_GlobalTheory_FinPl_LatMem_intAf_mul__b1fa65b54dae
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:00:32.799109+00:00
-- url     : https://prove2.me/theorems/c5775dd7-4846-5d25-8550-76c9f5ccfe29
-- title:
--   P2 M Global Theory Fin Pl Lat Mem int Af mul  b1fa65b54dae: P2 M Global Theory Fin Pl Lat Mem int Af mul  b1fa65b54dae
-- statement:
--   The P2 M Global Theory Fin Pl Lat Mem int Af mul  b1fa65b54dae construction uses the P2 M Global Theory Fin Pl Lat Mem int Af mul  b1fa65b54dae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemHomLatticeCompletionIffSupportedMaps.lean#L211-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemHomLatticeCompletionIffSupportedMaps.lean#L211-L214

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl Matrix
open IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 160000
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.LatMem
variable {D : D7}

theorem P2M_GlobalTheory_FinPl_LatMem_intAf_mul__b1fa65b54dae {α β : Af D.host.F} (hα : α ∈ intAf D.host.F) (hβ : β ∈ intAf D.host.F) :
    α * β ∈ intAf D.host.F := by sorry

alias «GlobalTheory».«FinPl».«LatMem».«intAf_mul'» := P2M_GlobalTheory_FinPl_LatMem_intAf_mul__b1fa65b54dae
