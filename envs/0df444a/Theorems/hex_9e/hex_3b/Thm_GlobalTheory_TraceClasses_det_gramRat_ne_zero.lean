-- Prove2me | Theorems.hex_9e.hex_3b.Thm_GlobalTheory_TraceClasses_det_gramRat_ne_zero
-- name    : GlobalTheory.TraceClasses.det_gramRat_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:12:06.896296+00:00
-- url     : https://prove2.me/theorems/9e3bfc69-0cc3-5efc-9b8a-2dd130b5cdf4
-- title:
--   Trace Classes: det gram Rat ne zero
-- statement:
--   The Trace Classes construction uses the det gram Rat ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L286-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L286-L298

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
variable (B : Module.Basis (Fin r) E (Fld P)) (k : Type) [CommRing k] [Algebra (maximalRealSubfield E) k]
variable {B} {b : Module.Basis (Fin r) (maximalRealSubfield E) (plus P)} (hB : ∀ i, B i = b i)
include hB

theorem GlobalTheory.TraceClasses.det_gramRat_ne_zero {t : plus P} (ht : t ≠ 0) : (gramRat P B t).det ≠ 0 := by sorry
