-- Prove2me | Theorems.hex_95.hex_0b.Thm_GlobalTheory_FrameAssemble_map_star_mul
-- name    : GlobalTheory.FrameAssemble.map_star_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:00:16.875356+00:00
-- url     : https://prove2.me/theorems/950b354e-66fb-5f83-a473-ce543e9762cb
-- title:
--   Frame Assemble: map star mul
-- statement:
--   The Frame Assemble construction uses the map star mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFrameOrthogonalExtension.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFrameOrthogonalExtension.lean#L14-L16

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cc.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFrameOrthogonalExtension
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift Formalism.BasicNotions.TH Matrix
open GlobalTheory GlobalTheory.FrameAssemble

theorem GlobalTheory.FrameAssemble.map_star_mul {m k l : Type} [Fintype k] (A : Matrix m k ℂ) (B : Matrix k l ℂ) :
    (A * B).map star = A.map star * B.map star := by sorry
