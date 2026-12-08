-- Prove2me | Theorems.hex_cd.hex_74.Thm_GlobalTheory_AutGrowth_continuousOn_toL_inv
-- name    : GlobalTheory.AutGrowth.continuousOn_toL_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T02:11:48.320493+00:00
-- url     : https://prove2.me/theorems/cd740ea9-e693-53e0-800d-548a556e268e
-- title:
--   Aut Growth: continuous On to L inv
-- statement:
--   The Aut Growth construction uses the continuous On to L inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealLieSmoothingMemSlowlyIncreasing.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealLieSmoothingMemSlowlyIncreasing.lean#L29-L33

import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_25.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSlowlyIncreasing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.AutGrowth
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.AutGrowth.continuousOn_toL_inv : ContinuousOn (fun x : Lie E a => toL (Matrix.of x)⁻¹) (invSet E a) := by sorry
