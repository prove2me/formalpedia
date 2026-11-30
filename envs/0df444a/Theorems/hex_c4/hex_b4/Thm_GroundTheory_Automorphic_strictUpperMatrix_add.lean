-- Prove2me | Theorems.hex_c4.hex_b4.Thm_GroundTheory_Automorphic_strictUpperMatrix_add
-- name    : GroundTheory.Automorphic.strictUpperMatrix_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:52:20.101232+00:00
-- url     : https://prove2.me/theorems/c4b495b0-4e57-5742-9032-76df2c08c6ed
-- title:
--   Automorphic: strict Upper Matrix add
-- statement:
--   The Automorphic construction uses the strict Upper Matrix add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaSubgroups.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaSubgroups.lean#L50-L53

import Mathlib
import Definitions.hex_43.hex_55.Def_GroundTheory_AutomorphicForms_RealGroups
import Definitions.hex_56.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StrictlyUpperRank
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set
open scoped ComplexOrder NNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]

theorem GroundTheory.Automorphic.strictUpperMatrix_add (v w : StrictUpperIndex n → 𝕜) :
    strictUpperMatrix (v + w) = strictUpperMatrix v + strictUpperMatrix w := by sorry
