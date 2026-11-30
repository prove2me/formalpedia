-- Prove2me | Theorems.hex_a6.hex_18.Thm_GlobalTheory_TamOne_frame_rel_bwd
-- name    : GlobalTheory.TamOne.frame_rel_bwd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:00:15.800065+00:00
-- url     : https://prove2.me/theorems/a61838b4-7bb6-561d-bb39-3956c22bcc4b
-- title:
--   Tam One: frame rel bwd
-- statement:
--   The Tam One construction uses the frame rel bwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitaryConjugateTransposeJ.lean#L65-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitaryConjugateTransposeJ.lean#L65-L80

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

theorem GlobalTheory.TamOne.frame_rel_bwd (hP : ∀ z, P z ↔ ∀ i, ((h⁻¹).1 *ᵥ z) i ∈ S)
    (hQ : ∀ z, Q z ↔ ∀ i, ∃ t ∈ I, (t : A) = ((h⁻¹).1 *ᵥ z) i) (X Y : Matrix (Fin r) (Fin r) A)
    (hD : ∀ i j, ∃ t ∈ I, (t : A) = ((h⁻¹).1 * X * h.1 - (h⁻¹).1 * Y * h.1) i j) (z : Fin r → A) (hz : P z) :
    Q ((X - Y) *ᵥ z) := by sorry
