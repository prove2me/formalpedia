-- Prove2me | Theorems.hex_9b.hex_98.Thm_GlobalTheory_traceForm_span_nondegenerate_map_iff
-- name    : GlobalTheory.traceForm_span_nondegenerate_map_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:38:59.442489+00:00
-- url     : https://prove2.me/theorems/9b98ebcb-8438-51eb-8287-3d1643813033
-- title:
--   Global Theory: trace Form span nondegenerate map iff
-- statement:
--   The Global Theory construction uses the trace Form span nondegenerate map iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TraceFormSpanRepNondegenerateMapRepIff.lean#L65-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TraceFormSpanRepNondegenerateMapRepIff.lean#L65-L81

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

theorem GlobalTheory.traceForm_span_nondegenerate_map_iff (A : ι → Matrix (Fin a) (Fin a) K) :
    (∀ x ∈ Submodule.span L (Set.range fun g => (A g).map (algebraMap K L)),
      (∀ g, (x * (A g).map (algebraMap K L)).trace = 0) → x = 0) ↔
    (∀ x ∈ Submodule.span K (Set.range A), (∀ g, (x * A g).trace = 0) → x = 0) := by sorry
