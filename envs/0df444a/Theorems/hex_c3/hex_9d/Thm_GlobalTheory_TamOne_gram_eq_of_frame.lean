-- Prove2me | Theorems.hex_c3.hex_9d.Thm_GlobalTheory_TamOne_gram_eq_of_frame
-- name    : GlobalTheory.TamOne.gram_eq_of_frame
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:00:24.378714+00:00
-- url     : https://prove2.me/theorems/c39d30c7-989c-53fe-9398-7140c94fc17c
-- title:
--   Tam One: gram eq of frame
-- statement:
--   The Tam One construction uses the gram eq of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitaryConjugateTransposeJ.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitaryConjugateTransposeJ.lean#L14-L22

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

theorem GlobalTheory.TamOne.gram_eq_of_frame (σ : A →+* A) (J : Matrix (Fin r) (Fin r) A) (h : GL (Fin r) A)
    (hh : Formalism.UG.cT σ h.1 * J * h.1 = 1) : J = Formalism.UG.cT σ (h⁻¹).1 * (h⁻¹).1 := by sorry
