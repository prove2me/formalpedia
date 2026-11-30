-- Prove2me | Theorems.hex_a7.hex_30.Thm_GroundTheory_Automorphic_ArchWhittakerC_PW_coef_expand
-- name    : GroundTheory.Automorphic.ArchWhittakerC.PW.coef_expand
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:42:55.744139+00:00
-- url     : https://prove2.me/theorems/a7306ee8-be34-52cb-b358-d44191a89fc8
-- title:
--   PW: coef expand
-- statement:
--   The PW construction uses the coef expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/PeterWeyl.lean#L200-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/PeterWeyl.lean#L200-L220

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

theorem GroundTheory.Automorphic.ArchWhittakerC.PW.coef_expand (N m : ℕ) (hm : m ≤ N) (r : ℂ) (k : U2) :
    (ent 1 0 k + r * ent 1 1 k) ^ m * (ent 0 0 k + r * ent 0 1 k) ^ (N - m) =
      ∑ d ∈ range (N + 1), r ^ d * coef N m d k := by sorry
