-- Prove2me | Theorems.hex_b5.hex_ed.Thm_GlobalTheory_SliceTwo_blkGL_mul_finGL
-- name    : GlobalTheory.SliceTwo.blkGL_mul_finGL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:58:48.376532+00:00
-- url     : https://prove2.me/theorems/b5ed01ac-ff30-5f97-8592-b3bfde46d402
-- title:
--   Slice Two: blk GL mul fin GL
-- statement:
--   The Slice Two construction uses the blk GL mul fin GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlkGLOneCorner.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlkGLOneCorner.lean#L82-L85

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_aa.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLOneCorner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.SliceTwo
open GlobalTheory.LeviGA
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}

theorem GlobalTheory.SliceTwo.blkGL_mul_finGL (hr : r ≤ a) (m₁ : GA E r) (m₂ : GA E (a - r)) (l : GL (Fin (a - r)) (Af E)) :
    blkGL hr (m₁, m₂ * finGL E (a - r) l) = blkGL hr (m₁, m₂) * finGL E a (blkGL hr (1, l)) := by sorry
