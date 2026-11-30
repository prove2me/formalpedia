-- Prove2me | Theorems.hex_5e.hex_ac.Thm_GlobalTheory_trace_map_linearForm_mul
-- name    : GlobalTheory.trace_map_linearForm_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:40:27.292597+00:00
-- url     : https://prove2.me/theorems/5eaccb62-b2d3-50c5-a8b0-00c6cf54b998
-- title:
--   Global Theory: trace map linear Form mul
-- statement:
--   The Global Theory construction uses the trace map linear Form mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TraceFormSpanRepNondegenerateMapRepIff.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TraceFormSpanRepNondegenerateMapRepIff.lean#L58-L63

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_e0.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceFormSpanRepNondegenerateMapRepIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
open GlobalTheory
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {a : ℕ}

theorem GlobalTheory.trace_map_linearForm_mul (φ : L →ₗ[K] K) (y : Matrix (Fin a) (Fin a) L)
    (m : Matrix (Fin a) (Fin a) K) :
    (y.map φ * m).trace = φ ((y * m.map (algebraMap K L)).trace) := by sorry
