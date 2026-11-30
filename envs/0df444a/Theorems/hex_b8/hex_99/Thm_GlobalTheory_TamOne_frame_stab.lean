-- Prove2me | Theorems.hex_b8.hex_99.Thm_GlobalTheory_TamOne_frame_stab
-- name    : GlobalTheory.TamOne.frame_stab
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:05:17.130992+00:00
-- url     : https://prove2.me/theorems/b8998a9d-2664-513b-9b7b-bd2adc8d5def
-- title:
--   Tam One: frame stab
-- statement:
--   The Tam One construction uses the frame stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitaryConjugateTransposeJ.lean#L82-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitaryConjugateTransposeJ.lean#L82-L95

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_af.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryConjugateTransposeJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
open GlobalTheory GlobalTheory.TamOne
variable {A : Type} [CommRing A] {r : ℕ}
variable (S : Subring A) (P : (Fin r → A) → Prop) (h : GL (Fin r) A)
variable (I : Ideal S) (Q : (Fin r → A) → Prop)

theorem GlobalTheory.TamOne.frame_stab (hP : ∀ z, P z ↔ ∀ i, ((h⁻¹).1 *ᵥ z) i ∈ S) (σ : A →+* A) (hσ : ∀ a ∈ S, σ a ∈ S)
    (M : Matrix (Fin r) (Fin r) A) (hMS : ∀ i j, M i j ∈ S) (hM : Formalism.UG.cT σ M * M = 1) (y : Fin r → A) :
    P y ↔ P ((h.1 * M * (h⁻¹).1) *ᵥ y) := by sorry
