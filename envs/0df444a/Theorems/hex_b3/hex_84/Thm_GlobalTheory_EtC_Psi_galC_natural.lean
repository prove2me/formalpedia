-- Prove2me | Theorems.hex_b3.hex_84.Thm_GlobalTheory_EtC_Psi_galC_natural
-- name    : GlobalTheory.EtC.Psi.galC_natural
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:42:01.229686+00:00
-- url     : https://prove2.me/theorems/b38462f9-65e1-4cf5-b8c0-0eafe1dfb1a7
-- title:
--   Psi: gal C natural
-- statement:
--   The Psi construction uses the gal C natural property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsLocalRingIntegralClosure.lean#L296-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsLocalRingIntegralClosure.lean#L296-L300

import Mathlib
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullHlComp
import Definitions.hex_c4.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsContinuousForgetForget
import Definitions.hex_b3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PullPreservesFiniteLimits
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_1c.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PullHXApply
import Definitions.hex_5e.hex_64.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsLocalRingIntegralClosure
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Psi
open GlobalTheory.EtC.Rel
variable (R : Type) [CommRing R]
variable {O : Type} [CommRing O] [HenselianLocalRing O] {K : Type} [Field K] [Algebra O K]
  {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra O Ω] [IsScalarTower O K Ω]
  {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of O))

theorem GlobalTheory.EtC.Psi.galC_natural {F G : Shv R} (φ : F ⟶ G) (σ : Ω ≃ₐ[K] Ω) :
    (pullC R (galSpMap p σ)).map (nbCMap R (iSp Ω p) (jGen K Ω p) φ) ≫ galC R p G σ =
      galC R p F σ ≫ nbCMap R (iSp Ω p) (jGen K Ω p) φ := by sorry
