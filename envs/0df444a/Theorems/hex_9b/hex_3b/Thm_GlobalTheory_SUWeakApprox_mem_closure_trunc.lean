-- Prove2me | Theorems.hex_9b.hex_3b.Thm_GlobalTheory_SUWeakApprox_mem_closure_trunc
-- name    : GlobalTheory.SUWeakApprox.mem_closure_trunc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:18:04.088224+00:00
-- url     : https://prove2.me/theorems/9b3b996a-a476-5689-8f6f-1ca226ffd8b4
-- title:
--   SUWeak Approx: mem closure trunc
-- statement:
--   The SUWeak Approx construction uses the mem closure trunc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureRationalPointsUnitaryGroup.lean#L175-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureRationalPointsUnitaryGroup.lean#L175-L245

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_9e.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLocAdele
import Definitions.hex_d6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureDivMem
import Definitions.hex_53.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureRationalPointsUnitaryGroup
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
open GlobalTheory GlobalTheory.SUWeakApprox
open Matrix
open Formalism.UG hiding sigR
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.SUWeakApprox.mem_closure_trunc [CharZero E] [FiniteDimensional F E] (A B : Type) [CommRing A] [Algebra F A]
    [TopologicalSpace A] [IsTopologicalRing A] [CommRing B] [Algebra F B] [TopologicalSpace B] [IsTopologicalRing B]
    [IsArtinianRing B] (π : A →ₐ[F] B) (s : B → A) (hs : Continuous s) (η : A) (hη : ∀ a, s (π a) = η * a)
    (hd : DenseRange (algebraMap F B)) (h1 : IsOpen {x : B | IsUnit x})
    (h2 : ∀ x : B, IsUnit x → ContinuousAt Ring.inverse x)
    (σ : E →ₐ[F] E) (hc : ∀ x, σ (σ x) = x) (hne : ∃ z, σ z ≠ z) {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) (hJ : cT (σ : E →+* E) J = J) (hdet : J.det ≠ 0)
    (g : Matrix (Fin n) (Fin n) (A ⊗[F] E)) (hg : cT (sigR A σ) g * JR A J * g = JR A J) (hg1 : g.det = 1)
    (hgη : algebraMap A (A ⊗[F] E) η • (g - 1) = g - 1) :
    g ∈ closure {m | ∃ γ : Matrix (Fin n) (Fin n) E, cT (σ : E →+* E) γ * J * γ = J ∧ γ.det = 1 ∧
      m = 1 + algebraMap A (A ⊗[F] E) η • (γ.map (inclR (F := F) A) - 1)} := by sorry
