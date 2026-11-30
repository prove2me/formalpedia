-- Prove2me | Theorems.hex_53.hex_6a.Thm_GlobalTheory_LieDisc_HAdjAlg_trace_map_cc
-- name    : GlobalTheory.LieDisc.HAdjAlg.trace_map_cc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:52:22.831241+00:00
-- url     : https://prove2.me/theorems/536ab272-fde8-50c5-8246-6e34f22a1e88
-- title:
--   HAdj Alg: trace map cc
-- statement:
--   The HAdj Alg construction uses the trace map cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdjointProperties.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdjointProperties.lean#L32-L33

import Mathlib
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_14.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdjointProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieDisc GlobalTheory.LieDisc.HAdjAlg
open NumberField Matrix GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.LieDisc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.LieDisc.HAdjAlg.trace_map_cc (A : Matrix (Fin r) (Fin r) E) : (A.map cc).trace = cc A.trace := by sorry
