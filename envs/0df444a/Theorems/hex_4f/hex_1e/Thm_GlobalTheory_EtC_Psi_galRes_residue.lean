-- Prove2me | Theorems.hex_4f.hex_1e.Thm_GlobalTheory_EtC_Psi_galRes_residue
-- name    : GlobalTheory.EtC.Psi.galRes_residue
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:41:57.353399+00:00
-- url     : https://prove2.me/theorems/4f1e9631-0395-59e5-a1b5-f84f4913442c
-- title:
--   Psi: gal Res residue
-- statement:
--   The Psi construction uses the gal Res residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsLocalRingIntegralClosure.lean#L67-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsLocalRingIntegralClosure.lean#L67-L68

import Mathlib
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullHlComp
import Definitions.hex_c4.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsContinuousForgetForget
import Definitions.hex_b3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PullPreservesFiniteLimits
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_1c.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PullHXApply
import Definitions.hex_5e.hex_64.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsLocalRingIntegralClosure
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
variable (O : Type) [CommRing O] [HenselianLocalRing O] (K : Type) [Field K] [Algebra O K]
  (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra O Ω] [IsScalarTower O K Ω]
variable {Ω}
variable {O K}

theorem GlobalTheory.EtC.Psi.galRes_residue (σ : Ω ≃ₐ[K] Ω) (x : integralClosure O Ω) :
    galRes σ (residue _ x) = residue _ (galInt O K σ x) := by sorry
