-- Prove2me | Theorems.hex_b4.hex_28.Thm_GlobalTheory_EtC_Tr_key_free
-- name    : GlobalTheory.EtC.Tr.key_free
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:13:21.218601+00:00
-- url     : https://prove2.me/theorems/b4283e6b-d61a-5d0b-9e5d-e1aa9610c066
-- title:
--   Tr: key free
-- statement:
--   The Tr construction uses the key free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RedCompatOfFiniteEtale.lean#L73-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RedCompatOfFiniteEtale.lean#L73-L94

import Mathlib
import Definitions.hex_36.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsZeroFreeSchOfIsEmpty
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_06.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodSemilinear
import Definitions.hex_08.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RedCompatOfFiniteEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr
open GlobalTheory.EtC.CupSpec
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

theorem GlobalTheory.EtC.Tr.key_free {Z X : Scheme.{0}} {f : Z ⟶ X} {I : Shv R} {J : Shv S} (A : freeSch R Z ⟶ I) (B : freeSch S Z ⟶ J)
    (ρ' : I ⟶ (restr φ).obj J)
    (hAB : ∀ V z, Sec.map B (freeGen S (yoneda.obj Z) V z) = Sec.map ρ' (Sec.map A (freeGen R (yoneda.obj Z) V z)))
    {tR : freeSch R X ⟶ freeSch R Z} (htR : IsTransfer R f tR) {tS : freeSch S X ⟶ freeSch S Z}
    (huniq : ∀ t, IsTransfer S f t → t = tS) (U : Scheme.{0}) (y : U ⟶ X) :
    Sec.map B (Sec.map tS (freeGen S (yoneda.obj X) U y)) =
      Sec.map ρ' (Sec.map A (Sec.map tR (freeGen R (yoneda.obj X) U y))) := by sorry
