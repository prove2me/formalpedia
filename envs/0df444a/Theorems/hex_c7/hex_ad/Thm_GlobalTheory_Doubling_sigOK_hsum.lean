-- Prove2me | Theorems.hex_c7.hex_ad.Thm_GlobalTheory_Doubling_sigOK_hsum
-- name    : GlobalTheory.Doubling.sigOK_hsum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:52:32.245129+00:00
-- url     : https://prove2.me/theorems/c7adb24c-3643-59b7-aa93-6f33d6adf9ae
-- title:
--   Doubling: sig OK hsum
-- statement:
--   The Doubling construction uses the sig OK hsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsGLSubmatrix.lean#L185-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsGLSubmatrix.lean#L185-L203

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

theorem GlobalTheory.Doubling.sigOK_hsum {V W : HSpace E} (h : V.SigOK) (h' : W.SigOK) : (hsum V W).SigOK := by sorry
