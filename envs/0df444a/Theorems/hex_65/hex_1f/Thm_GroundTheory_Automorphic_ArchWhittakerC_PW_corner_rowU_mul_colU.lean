-- Prove2me | Theorems.hex_65.hex_1f.Thm_GroundTheory_Automorphic_ArchWhittakerC_PW_corner_rowU_mul_colU
-- name    : GroundTheory.Automorphic.ArchWhittakerC.PW.corner_rowU_mul_colU
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:42:51.132409+00:00
-- url     : https://prove2.me/theorems/651f8da3-47cf-55b5-837e-a580ddc75f60
-- title:
--   PW: corner row U mul col U
-- statement:
--   The PW construction uses the corner row U mul col U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/PeterWeyl.lean#L299-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/PeterWeyl.lean#L299-L305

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

theorem GroundTheory.Automorphic.ArchWhittakerC.PW.corner_rowU_mul_colU (s r : ℂ) (k : U2) :
    (((rowU _ _ (normSq_unit s) * k * colU _ _ (normSq_unit r) : U2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) =
      ((Real.sqrt (1 + normSq s))⁻¹ * (Real.sqrt (1 + normSq r))⁻¹ : ℂ) *
        (ent 0 0 k + r * ent 0 1 k + s * ent 1 0 k + s * r * ent 1 1 k) := by sorry
