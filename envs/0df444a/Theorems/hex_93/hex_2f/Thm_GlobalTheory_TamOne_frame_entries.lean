-- Prove2me | Theorems.hex_93.hex_2f.Thm_GlobalTheory_TamOne_frame_entries
-- name    : GlobalTheory.TamOne.frame_entries
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:00:15.707976+00:00
-- url     : https://prove2.me/theorems/932f6390-792f-547f-862d-1eac07297747
-- title:
--   Tam One: frame entries
-- statement:
--   The Tam One construction uses the frame entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitaryConjugateTransposeJ.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitaryConjugateTransposeJ.lean#L49-L52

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

theorem GlobalTheory.TamOne.frame_entries (hP : ∀ z, P z ↔ ∀ i, ((h⁻¹).1 *ᵥ z) i ∈ S) (X : Matrix (Fin r) (Fin r) A)
    (hX : ∀ y, P y ↔ P (X *ᵥ y)) (i j : Fin r) : ((h⁻¹).1 * X * h.1) i j ∈ S := by sorry
