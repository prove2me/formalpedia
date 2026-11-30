-- Prove2me | Theorems.hex_6d.hex_07.Thm_GlobalTheory_TraceClasses_toLocal_unitOf
-- name    : GlobalTheory.TraceClasses.toLocal_unitOf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:11:58.319575+00:00
-- url     : https://prove2.me/theorems/6d076565-6d86-5f74-9705-78633af3aa8f
-- title:
--   Trace Classes: to Local unit Of
-- statement:
--   The Trace Classes construction uses the to Local unit Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L363-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L363-L367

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

theorem GlobalTheory.TraceClasses.toLocal_unitOf (k : Type) [CommRing k] [Algebra (maximalRealSubfield E) k] (t : (plus P)ˣ) :
    toLocal P k (unitOf P (maximalRealSubfield E) t) = unitOf P k t := by sorry
