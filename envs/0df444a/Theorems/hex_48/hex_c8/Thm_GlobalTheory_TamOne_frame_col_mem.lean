-- Prove2me | Theorems.hex_48.hex_c8.Thm_GlobalTheory_TamOne_frame_col_mem
-- name    : GlobalTheory.TamOne.frame_col_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:00:11.353714+00:00
-- url     : https://prove2.me/theorems/48c8a7fc-3723-5034-a46e-70bebc3cf8ea
-- title:
--   Tam One: frame col mem
-- statement:
--   The Tam One construction uses the frame col mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitaryConjugateTransposeJ.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitaryConjugateTransposeJ.lean#L42-L47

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

theorem GlobalTheory.TamOne.frame_col_mem (hP : ∀ z, P z ↔ ∀ i, ((h⁻¹).1 *ᵥ z) i ∈ S) (j : Fin r) : P (h.1 *ᵥ Pi.single j 1) := by sorry
