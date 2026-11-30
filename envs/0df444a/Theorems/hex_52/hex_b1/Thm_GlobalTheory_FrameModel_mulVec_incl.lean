-- Prove2me | Theorems.hex_52.hex_b1.Thm_GlobalTheory_FrameModel_mulVec_incl
-- name    : GlobalTheory.FrameModel.mulVec_incl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:10:48.097875+00:00
-- url     : https://prove2.me/theorems/52b1e819-a6c4-4663-a809-d7b79accd43a
-- title:
--   Frame Model: mul Vec incl
-- statement:
--   The Frame Model construction uses the mul Vec incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSpanValuationSubringIff.lean#L128-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSpanValuationSubringIff.lean#L128-L133

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_a2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanValuationSubringIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix
open GlobalTheory GlobalTheory.FrameModel
variable {C : Type} [Field C] (v : Valuation C NNReal) {O : Type} [CommRing O] [Algebra O C]

theorem GlobalTheory.FrameModel.mulVec_incl {h k : ℕ} (X : Matrix (Fin k) (Fin h) O) (t : Fin h → O) :
    X.map (algebraMap O C) *ᵥ incl C h t = incl C k (X *ᵥ t) := by sorry
