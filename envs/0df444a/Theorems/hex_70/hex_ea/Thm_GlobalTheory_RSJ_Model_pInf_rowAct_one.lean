-- Prove2me | Theorems.hex_70.hex_ea.Thm_GlobalTheory_RSJ_Model_pInf_rowAct_one
-- name    : GlobalTheory.RSJ.Model.pInf_rowAct_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:24:24.740013+00:00
-- url     : https://prove2.me/theorems/70ea58f3-0b2e-5a2e-a9fc-f538878809f4
-- title:
--   Model: p Inf row Act one
-- statement:
--   The Model construction uses the p Inf row Act one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NegOneNotMemNatLat.lean#L156-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NegOneNotMemNatLat.lean#L156-L158

import Mathlib
import Definitions.hex_88.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ZintZero
import Definitions.hex_50.hex_14.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NegOneNotMemNatLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.RSJ GlobalTheory.RSJ.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.RSJ.Model.pInf_rowAct_one (ξ : Fin a → E) (i : Fin a) (w : InfinitePlace E) :
    pInf E (rowAct ξ 1 i) w = w.embedding (ξ i) := by sorry
