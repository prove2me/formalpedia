-- Prove2me | Theorems.hex_8d.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_blockInt_monomial_c895de096c94
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_blockInt_monomial_c895de096c94
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:02:05.227803+00:00
-- url     : https://prove2.me/theorems/8d1fb3cd-3c32-50d2-ae7c-020c346b826b
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique block Int monomial c895de096c94: P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique block Int monomial c895de09
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique block Int monomial c895de096c94 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique block Int monomial c895de096c94 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L247-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L247-L253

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_blockInt_monomial_c895de096c94 (b : Ψ × Fin N →₀ ℕ) (a : ℚ) :
    blockInt Ψ N j (monomial b a) = ∑ w ∈ Finset.univ.filter (IsBlockPerm Ψ N j),
      weylSign Ψ N w * (if Finsupp.mapDomain (weylAct Ψ N w) b = rhoBlock Ψ N j then a else 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«BlockAltUnique».«blockInt_monomial» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_blockInt_monomial_c895de096c94
