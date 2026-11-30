-- Prove2me | Theorems.hex_7b.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_blockPerm_unique_347d383f2fc6
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_blockPerm_unique_347d383f2fc6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:02:25.946394+00:00
-- url     : https://prove2.me/theorems/7bf5a31b-761e-5f9e-af55-d4adc7efbd1a
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique block Perm unique 347d383f2fc6: P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique block Perm unique 347d383f2f
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique block Perm unique 347d383f2fc6 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique block Perm unique 347d383f2fc6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L85-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L85-L93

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_blockPerm_unique_347d383f2fc6 (b : Ψ × Fin N →₀ ℕ) (w w' : Ψ → Perm (Fin N)) (hw : IsBlockPerm Ψ N j w)
    (hw' : IsBlockPerm Ψ N j w') (h : Finsupp.mapDomain (weylAct Ψ N w) b = rhoBlock Ψ N j)
    (h' : Finsupp.mapDomain (weylAct Ψ N w') b = rhoBlock Ψ N j) : w = w' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«BlockAltUnique».«blockPerm_unique» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_blockPerm_unique_347d383f2fc6
