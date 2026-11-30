-- Prove2me | Theorems.hex_7b.hex_46.Thm_GlobalTheory_Doubling_frame_hsum_inl
-- name    : GlobalTheory.Doubling.frame_hsum_inl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:52:03.308639+00:00
-- url     : https://prove2.me/theorems/7b463686-eefd-508f-ad90-69356cbbb4c8
-- title:
--   Doubling: frame hsum inl
-- statement:
--   The Doubling construction uses the frame hsum inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsGLSubmatrix.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsGLSubmatrix.lean#L64-L66

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_f0.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemSiegelOfIffRightAct
import Definitions.hex_71.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsGLSubmatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open NumberField Matrix Formalism.BasicNotions Formalism.UG GlobalTheory.AdelicU
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.Doubling.frame_hsum_inl (V W : HSpace E) (i : Fin V.rank) :
    (hsum V W).frame (finSumFinEquiv (.inl i)) = (V.frame i, 0) := by sorry
