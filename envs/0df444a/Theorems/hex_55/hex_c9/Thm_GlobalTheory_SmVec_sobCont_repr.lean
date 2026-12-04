-- Prove2me | Theorems.hex_55.hex_c9.Thm_GlobalTheory_SmVec_sobCont_repr
-- name    : GlobalTheory.SmVec.sobCont_repr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:16:32.13448+00:00
-- url     : https://prove2.me/theorems/55c91680-b3c8-5b3c-8279-d023ed1524fd
-- title:
--   Sm Vec: sob Cont repr
-- statement:
--   The Sm Vec construction uses the sob Cont repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SobolevContinuousFormSumLieWordInner.lean#L35-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SobolevContinuousFormSumLieWordInner.lean#L35-L61

import Mathlib
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Definitions.hex_0e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertSchurOfAdjointClosed
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandInvariantCommRightTranslation
import Definitions.hex_d3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SobolevContinuousFormSumLieWordInner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Mult GlobalTheory.SmVec MeasureTheory Matrix Filter
open scoped TensorProduct ContDiff InnerProductSpace Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SmVec

theorem GlobalTheory.SmVec.sobCont_repr : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (P G : Matrix (Fin n) (Fin n) ℂ), IsUnit P → Pᴴ * Formalism.REAL.Jm ε * P = G → IsURepOn (UJset ε) σ → ∀ ℓ : H →ₗ[ℂ] ℂ, Sobolev₂ (lieG G) (trRep σ P) ℓ → ∃ (m : ℕ) (ls : Fin m → List (Matrix (Fin n) (Fin n) ℂ)) (a : Fin m → H), (∀ i, ∀ X ∈ ls i, X ∈ lieG G) ∧ ∀ w ∈ smSub G (trRep σ P), ℓ w = ∑ i, ⟪a i, word (trRep σ P) (ls i) w⟫_ℂ := by sorry
