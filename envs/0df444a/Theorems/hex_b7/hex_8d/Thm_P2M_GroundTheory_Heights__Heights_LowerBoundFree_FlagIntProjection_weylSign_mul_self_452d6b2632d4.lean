-- Prove2me | Theorems.hex_b7.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntProjection_weylSign_mul_self_452d6b2632d4
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntProjection_weylSign_mul_self_452d6b2632d4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:55:00.879689+00:00
-- url     : https://prove2.me/theorems/b78d801b-720e-535e-b70c-2e344beb2488
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Projection weyl Sign mul self 452d6b2632d4: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Projection weyl Sign mul self 45
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Projection weyl Sign mul self 452d6b2632d4 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Projection weyl Sign mul self 452d6b2632d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntProjection.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntProjection.lean#L34-L39

import Mathlib
import Definitions.hex_22.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntProjection
import Definitions.hex_19.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBlockAltUnique
import Definitions.hex_16.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuDegree
import Definitions.hex_ef.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuProd
import Definitions.hex_9e.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuOne
import Definitions.hex_d5.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial Equiv
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntProjection
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ)
omit [DecidableEq Ψ]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntProjection_weylSign_mul_self_452d6b2632d4 (w : Ψ → Perm (Fin N)) : weylSign Ψ N w * weylSign Ψ N w = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntProjection».«weylSign_mul_self» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntProjection_weylSign_mul_self_452d6b2632d4
