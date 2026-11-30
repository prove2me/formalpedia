-- Prove2me | Theorems.hex_b7.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_rhoBlock_inj_0816b653d533
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_rhoBlock_inj_0816b653d533
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:02:05.221346+00:00
-- url     : https://prove2.me/theorems/b7f9ba4e-1d65-5be7-ad3c-3d18ec064eca
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique rho Block inj 0816b653d533: P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique rho Block inj 0816b653d533
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique rho Block inj 0816b653d533 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique rho Block inj 0816b653d533 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L70-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L70-L81

import Mathlib
import Definitions.hex_d5.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection
import Definitions.hex_67.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlockAltUnique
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
open GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)
omit [DecidableEq Ψ]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_rhoBlock_inj_0816b653d533 (τ : Ψ) (i k : Fin N) (hik : ((i : ℕ) < j ↔ (k : ℕ) < j))
    (h : rhoBlock Ψ N j (τ, i) = rhoBlock Ψ N j (τ, k)) : i = k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«BlockAltUnique».«rhoBlock_inj» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_rhoBlock_inj_0816b653d533
