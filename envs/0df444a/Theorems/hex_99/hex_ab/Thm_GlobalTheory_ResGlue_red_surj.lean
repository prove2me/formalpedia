-- Prove2me | Theorems.hex_99.hex_ab.Thm_GlobalTheory_ResGlue_red_surj
-- name    : GlobalTheory.ResGlue.red_surj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:08:23.927018+00:00
-- url     : https://prove2.me/theorems/99abd3af-6910-5c38-914e-07f359b548fe
-- title:
--   Res Glue: red surj
-- statement:
--   The Res Glue construction uses the red surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodFormResidueFieldData.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodFormResidueFieldData.lean#L38-L40

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFormResidueFieldData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.ResGlue
variable {A : Type} [CommRing A]

theorem GlobalTheory.ResGlue.red_surj (S : Subring A) (ϖ : A) (x : Res S ϖ) : ∃ s ∈ S, x = red S ϖ s := by sorry
