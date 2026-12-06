-- Prove2me | Theorems.hex_78.hex_fc.Thm_P2M_GlobalTheory_BSP_mem__Locus_f10841b18cbc
-- name    : P2M_GlobalTheory_BSP_mem__Locus_f10841b18cbc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:54:56.477737+00:00
-- url     : https://prove2.me/theorems/78fcbd0a-4fda-575a-b72d-e2d48ae5fff2
-- title:
--   P2 M Global Theory BSP mem  Locus f10841b18cbc: P2 M Global Theory BSP mem  Locus f10841b18cbc
-- statement:
--   The P2 M Global Theory BSP mem  Locus f10841b18cbc construction uses the P2 M Global Theory BSP mem  Locus f10841b18cbc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DeltaStructureOfWittLengthTwoSection.lean#L158-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DeltaStructureOfWittLengthTwoSection.lean#L158-L160

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Prism
open GlobalTheory GlobalTheory.BSP
variable (l : ℕ) {A B : Type} [CommRing A] [CommRing B]
variable {l} [hl : Fact l.Prime]

theorem P2M_GlobalTheory_BSP_mem__Locus_f10841b18cbc {D : Delta l A} {D' : Delta l B} {f : A →+* B} {a : A} :
    a ∈ δLocus D D' f ↔ f (D.δ a) = D'.δ (f a) := by sorry

alias «GlobalTheory».«BSP».«mem_δLocus» := P2M_GlobalTheory_BSP_mem__Locus_f10841b18cbc
