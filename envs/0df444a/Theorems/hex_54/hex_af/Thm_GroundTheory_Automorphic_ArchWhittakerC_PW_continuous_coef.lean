-- Prove2me | Theorems.hex_54.hex_af.Thm_GroundTheory_Automorphic_ArchWhittakerC_PW_continuous_coef
-- name    : GroundTheory.Automorphic.ArchWhittakerC.PW.continuous_coef
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:42:57.550541+00:00
-- url     : https://prove2.me/theorems/54af1dca-0c3d-5283-b355-d61374687307
-- title:
--   PW: continuous coef
-- statement:
--   The PW construction uses the continuous coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/PeterWeyl.lean#L222-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/PeterWeyl.lean#L222-L224

import Mathlib
import Definitions.hex_34.hex_f7.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_InstMeasurableSpaceU2
import Definitions.hex_44.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqZeroOfForallIntegralCoeff
import Definitions.hex_6b.hex_31.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_PeterWeyl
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

theorem GroundTheory.Automorphic.ArchWhittakerC.PW.continuous_coef (N m d : ℕ) : Continuous (coef N m d) := by sorry
