-- Prove2me | Theorems.hex_57.hex_79.Thm_GlobalTheory_TraceClasses_exists_unitOf_eq
-- name    : GlobalTheory.TraceClasses.exists_unitOf_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:19:17.38927+00:00
-- url     : https://prove2.me/theorems/57790cb5-78be-5967-8ee1-73a94315523b
-- title:
--   Trace Classes: exists unit Of eq
-- statement:
--   The Trace Classes construction uses the exists unit Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L475-L499
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L475-L499

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
variable {θ : E} (h0 : θ ≠ 0) (hθ : IsCMField.complexConj E θ = -θ) {d : plus P}
  (hd : (d : Fld P) = algebraMap E _ θ * algebraMap E _ θ)
include h0 hθ
include hd

theorem GlobalTheory.TraceClasses.exists_unitOf_eq {G : Matrix (Fin r) (Fin r) E} (hG : ∀ a b, IsCMField.complexConj E (G a b) = G b a)
    (hG0 : G.det ≠ 0)
    (x : ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)), (v.adicCompletion (maximalRealSubfield E) ⊗[(maximalRealSubfield E)] plus P)ˣ)
    (y : ∀ v : InfinitePlace (maximalRealSubfield E), (v.Completion ⊗[(maximalRealSubfield E)] plus P)ˣ)
    (hx : ∀ v, Isometric P _ G (x v).1) (hy : ∀ v, Isometric P _ G (y v).1)
    (hu : {v | ¬ IsUnitClass P v (x v)}.Finite) :
    ∃ t : (plus P)ˣ, (∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)),
        (unitOf P (v.adicCompletion (maximalRealSubfield E)) t : NormClass P (v.adicCompletion (maximalRealSubfield E))) = x v) ∧
      ∀ v : InfinitePlace (maximalRealSubfield E), (unitOf P v.Completion t : NormClass P v.Completion) = y v := by sorry
