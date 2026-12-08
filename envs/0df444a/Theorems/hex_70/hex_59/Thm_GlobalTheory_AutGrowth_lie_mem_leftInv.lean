-- Prove2me | Theorems.hex_70.hex_59.Thm_GlobalTheory_AutGrowth_lie_mem_leftInv
-- name    : GlobalTheory.AutGrowth.lie_mem_leftInv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:09:36.033798+00:00
-- url     : https://prove2.me/theorems/70596a6e-b490-5deb-8c87-919320f3c0c1
-- title:
--   Aut Growth: lie mem left Inv
-- statement:
--   The Aut Growth construction uses the lie mem left Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreCompMemKinfEquivariantAutomorphicMaps.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreCompMemKinfEquivariantAutomorphicMaps.lean#L21-L29

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_f5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemZalgCommuteCompactRep
import Definitions.hex_77.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompMemKinfEquivariantAutomorphicMaps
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
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.AutGrowth.lie_mem_leftInv (X : Lie E a) {ψ : Sm E a} (h : ψ ∈ leftInv E a) : lie E a X ψ ∈ leftInv E a := by sorry
