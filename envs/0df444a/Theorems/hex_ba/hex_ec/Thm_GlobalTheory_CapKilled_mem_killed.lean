-- Prove2me | Theorems.hex_ba.hex_ec.Thm_GlobalTheory_CapKilled_mem_killed
-- name    : GlobalTheory.CapKilled.mem_killed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T02:48:26.609018+00:00
-- url     : https://prove2.me/theorems/baec8bbd-ae95-5307-82a0-9d98ebee13db
-- title:
--   Cap Killed: mem killed
-- statement:
--   The Cap Killed construction uses the mem killed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemKilled.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemKilled.lean#L43-L45

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_77.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompMemKinfEquivariantAutomorphicMaps
import Definitions.hex_bd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKilled
import Theorems.hex_76.hex_4b.Thm_GlobalTheory_CuspMult_mem_killed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.AutGrowth
open GlobalTheory GlobalTheory.CapKilled
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CapKilled.mem_killed {q : (E →+* ℂ) → ℂ → Polynomial ℂ} {ψ : Sm E a} :
    ψ ∈ killed E a q ↔ ∀ τ u, Polynomial.aeval (cap τ u) (q τ u) ψ = 0 := by sorry
