-- Prove2me | Theorems.hex_9c.hex_bd.Thm_GlobalTheory_SHColim_strictlyHenselian_isColimit
-- name    : GlobalTheory.SHColim.strictlyHenselian_isColimit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T02:26:25.315085+00:00
-- url     : https://prove2.me/theorems/9cbd4ec0-22d1-54d9-a719-bcd82462470b
-- title:
--   SHColim: strictly Henselian is Colimit
-- statement:
--   The SHColim construction uses the strictly Henselian is Colimit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StrictlyHenselianIsColimit.lean#L430-L448
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StrictlyHenselianIsColimit.lean#L430-L448

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_1f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrictHenselisation
import Definitions.hex_95.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomExtLocalization
import Definitions.hex_e7.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndEtaleLocalizedPiecesTrans
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomOfIsStrictHenselisation
import Definitions.hex_d0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StrictlyHenselianIsColimit
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.SHColim
attribute [instance] SHD.ring SHD.alg SHD.hens SHD.loc

theorem GlobalTheory.SHColim.strictlyHenselian_isColimit : ∀ (q : ℕ) (A : Type) [CommRing A] [IsLocalRing A], SH A → IsUnit (q : A) →
  ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J) (D : J ⥤ CommRingCat.{0})
    (ι : D ⟶ (Functor.const J).obj (CommRingCat.of A)) (_ : IsColimit (Cocone.mk _ ι))
    (hl : ∀ j, IsLocalRing (D.obj j)),
    (∀ j, ∃ (B : Type) (_ : CommRing B) (_ : Algebra.FiniteType ℤ B)
      (s : Spec (CommRingCat.of (D.obj j)) ⟶ Spec (CommRingCat.of B)), IsStalk (D.obj j) s) ∧
    (∀ j, IsUnit (q : D.obj j)) ∧ (∀ {j k : J} (f : j ⟶ k), IsLocalHom (D.map f).hom) ∧
    ∀ j, IsLocalHom (ι.app j).hom := by sorry
