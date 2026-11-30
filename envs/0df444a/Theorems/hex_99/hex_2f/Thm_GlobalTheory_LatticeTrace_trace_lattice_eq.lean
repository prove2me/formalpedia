-- Prove2me | Theorems.hex_99.hex_2f.Thm_GlobalTheory_LatticeTrace_trace_lattice_eq
-- name    : GlobalTheory.LatticeTrace.trace_lattice_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:59:58.330559+00:00
-- url     : https://prove2.me/theorems/992fa6b8-18c4-4327-a525-fbb840ad551b
-- title:
--   Lattice Trace: trace lattice eq
-- statement:
--   The Lattice Trace construction uses the trace lattice eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceRingOfIntegersActionLatticeEq.lean#L7-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceRingOfIntegersActionLatticeEq.lean#L7-L74

import Mathlib
import Definitions.hex_23.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleDvdOfDvdCharpolyOfAevalMatrix
import Definitions.hex_c8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceRingOfIntegersActionLatticeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial IntermediateField
open GlobalTheory GlobalTheory.LatticeTrace

theorem GlobalTheory.LatticeTrace.trace_lattice_eq : ∀ (F : Type) [Field F] [NumberField F] (O : Type) [Ring O] [Algebra (𝓞 F) O] (La : Type) [AddCommGroup La] [Module O La] [Module.Free ℤ La] [Module.Finite ℤ La] (k : ℕ), Module.finrank ℤ La = k * Module.finrank ℚ F → ∀ c : 𝓞 F, ((LinearMap.trace ℤ La (DistribMulAction.toAddMonoidHom La (algebraMap (𝓞 F) O c)).toIntLinearMap : ℤ) : ℂ) = (k : ℂ) * ∑ τ : F →+* ℂ, τ (c : F) := by sorry
