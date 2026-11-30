-- Prove2me | Theorems.hex_93.hex_58.Thm_GroundTheory_Automorphic_coe_diagPosOf_inv
-- name    : GroundTheory.Automorphic.coe_diagPosOf_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:47:03.344139+00:00
-- url     : https://prove2.me/theorems/93580e32-1712-5d8b-83d7-32a1627075f2
-- title:
--   Automorphic: coe diag Pos Of inv
-- statement:
--   The Automorphic construction uses the coe diag Pos Of inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaSubgroups.lean#L275-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaSubgroups.lean#L275-L276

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

theorem GroundTheory.Automorphic.coe_diagPosOf_inv (a : PosDiag n) :
    (((diagPosOf a)⁻¹ : GL n 𝕜) : Matrix n n 𝕜) = diagonal fun i => ((a.1 i)⁻¹ : 𝕜) := by sorry
