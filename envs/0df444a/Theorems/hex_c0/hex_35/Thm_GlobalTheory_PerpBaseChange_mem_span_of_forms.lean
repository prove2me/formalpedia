-- Prove2me | Theorems.hex_c0.hex_35.Thm_GlobalTheory_PerpBaseChange_mem_span_of_forms
-- name    : GlobalTheory.PerpBaseChange.mem_span_of_forms
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:07:13.889568+00:00
-- url     : https://prove2.me/theorems/c0352dfb-9626-513b-846d-72d8b40426b3
-- title:
--   Perp Base Change: mem span of forms
-- statement:
--   The Perp Base Change construction uses the mem span of forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PerpSetBaseChange.lean#L24-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PerpSetBaseChange.lean#L24-L75

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PerpSetBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField Finset
open GlobalTheory GlobalTheory.PerpBaseChange

theorem GlobalTheory.PerpBaseChange.mem_span_of_forms {E A : Type} [Field E] [CommRing A] (ι : E →+* A) {n : ℕ}
    (S : Set (Module.Dual E (Fin n → E))) (u : Fin n → A)
    (hu : ∀ φ ∈ S, ∑ j, ι (φ (Pi.single j 1)) * u j = 0) :
    u ∈ Submodule.span A ((fun w : Fin n → E => fun i => ι (w i)) '' {y | ∀ φ ∈ S, φ y = 0}) := by sorry
