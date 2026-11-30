-- Prove2me | Theorems.hex_d4.hex_3c.Thm_GroundTheory_Automorphic_ArchWhittakerC_PW_Lam_shift
-- name    : GroundTheory.Automorphic.ArchWhittakerC.PW.Lam_shift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:42:56.055833+00:00
-- url     : https://prove2.me/theorems/d43c6940-aae9-5964-aa93-acb44cedc095
-- title:
--   PW: Lam shift
-- statement:
--   The PW construction uses the Lam shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/PeterWeyl.lean#L77-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/PeterWeyl.lean#L77-L83

import Mathlib
import Definitions.hex_34.hex_f7.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_InstMeasurableSpaceU2
import Definitions.hex_44.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqZeroOfForallIntegralCoeff
import Definitions.hex_6b.hex_31.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_PeterWeyl
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open GroundTheory.Automorphic.ArchWhittakerC.PW
open Matrix MeasureTheory Complex Finset Polynomial
variable (g : U2 → ℂ)
variable {g}

theorem GroundTheory.Automorphic.ArchWhittakerC.PW.Lam_shift (hg : Continuous g) (q : ℤ) (α β γ δ : ℕ) :
    abelian₂ g q (mono (α + 1) β γ (δ + 1)) - abelian₂ g q (mono α (β + 1) (γ + 1) δ) =
      abelian₂ g (q + 1) (mono α β γ δ) := by sorry
