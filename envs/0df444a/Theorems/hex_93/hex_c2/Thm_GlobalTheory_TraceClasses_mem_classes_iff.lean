-- Prove2me | Theorems.hex_93.hex_c2.Thm_GlobalTheory_TraceClasses_mem_classes_iff
-- name    : GlobalTheory.TraceClasses.mem_classes_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:28:58.186075+00:00
-- url     : https://prove2.me/theorems/93c2f26d-f8ec-4053-a04a-9b71c701ee0e
-- title:
--   Trace Classes: mem classes iff
-- statement:
--   The Trace Classes construction uses the mem classes iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L369-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L369-L374

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.QuadSymbol GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField GlobalTheory.HermLocal
open scoped TensorProduct Matrix ComplexConjugate
open GlobalTheory GlobalTheory.TraceClasses
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (P : SelfRecip E r)

theorem GlobalTheory.TraceClasses.mem_classes_iff (k : Type) [CommRing k] [Algebra (maximalRealSubfield E) k] (G : Matrix (Fin r) (Fin r) E)
    (x : (k ⊗[(maximalRealSubfield E)] plus P)ˣ) : (x : NormClass P k) ∈ classes P k G ↔ Isometric P k G x := by sorry
