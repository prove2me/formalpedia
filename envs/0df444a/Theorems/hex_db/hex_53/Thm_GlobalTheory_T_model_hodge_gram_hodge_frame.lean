-- Prove2me | Theorems.hex_db.hex_53.Thm_GlobalTheory_T_model_hodge_gram_hodge_frame
-- name    : GlobalTheory.T.model_hodge_gram_hodge_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:03:28.782033+00:00
-- url     : https://prove2.me/theorems/db53a017-0fe3-5c93-a013-a79364110c6a
-- title:
--   T: model hodge gram hodge frame
-- statement:
--   The T construction uses the model hodge gram hodge frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelHodgeGramHodgeFrameStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelHodgeGramHodgeFrameStatement.lean#L11-L12

import Mathlib
import Definitions.hex_20.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGramHodgeFrame
import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_3f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGramHodgeFrameStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory.HodgeLocGeo
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.model_hodge_gram_hodge_frame : ∀ {ι : Type} [Fintype ι] {p q : ℕ} (U : Set (ι → ℂ)) (Z : (ι → ℂ) → Matrix (Fin p) (Fin q) ℂ), IsOpen U → (∀ a b, DifferentiableOn ℂ (fun x => Z x a b) U) → (∀ x ∈ U, (1 - (Z x)ᴴ * Z x).PosDef) → GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram.IsHodgeFrame U (fun x => modelHodgeGram (Z x)) := by sorry
