-- Prove2me | Theorems.hex_66.hex_60.Thm_GlobalTheory_TraceClasses_gramForm_eq
-- name    : GlobalTheory.TraceClasses.gramForm_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:12:48.3752+00:00
-- url     : https://prove2.me/theorems/66600aff-126e-58f7-9d8f-b5cd9833d61c
-- title:
--   Trace Classes: gram Form eq
-- statement:
--   The Trace Classes construction uses the gram Form eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L208-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L208-L210

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem GlobalTheory.TraceClasses.gramForm_eq (G : Matrix (Fin r) (Fin r) E) (u u' : Fin r → k ⊗[(maximalRealSubfield E)] E) :
    gramForm k G u u' = u ⬝ᵥ (G.map fun e => (1 : k) ⊗ₜ[(maximalRealSubfield E)] e) *ᵥ fun j => ccBase E k (u' j) := by sorry
