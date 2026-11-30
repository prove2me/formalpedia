-- Prove2me | Theorems.hex_4d.hex_f3.Thm_GlobalTheory_HilbAff_ker_kappa_eq
-- name    : GlobalTheory.HilbAff.ker_kappa_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:00:20.38809+00:00
-- url     : https://prove2.me/theorems/4df39306-5470-4920-bedf-cfc3ad9dc173
-- title:
--   Hilb Aff: ker kappa eq
-- statement:
--   The Hilb Aff construction uses the ker kappa eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaApplyEq.lean#L74-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaApplyEq.lean#L74-L79

import Mathlib
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSecAlgTop
import Definitions.hex_27.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaApplyEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
open GlobalTheory GlobalTheory.HilbAff
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]

theorem GlobalTheory.HilbAff.ker_kappa_eq {T : Scheme.{0}} (g : T ⟶ Spec (CommRingCat.of A))
    (I : (pullback (str A B) g).IdealSheafData) (U : T.Opens) :
    RingHom.ker (kappa A B g I U) =
      Ideal.comap (theta A B g U) (RingHom.ker (I.subschemeι.app ((pullback.snd (str A B) g) ⁻¹ᵁ U)).hom) := by sorry
