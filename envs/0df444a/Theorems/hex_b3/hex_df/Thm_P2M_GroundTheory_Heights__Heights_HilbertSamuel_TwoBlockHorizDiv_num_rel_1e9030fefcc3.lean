-- Prove2me | Theorems.hex_b3.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_num_rel_1e9030fefcc3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_num_rel_1e9030fefcc3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:21:10.181389+00:00
-- url     : https://prove2.me/theorems/b3dfa203-3c8a-44a8-94ca-859ffef40dc7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div num rel 1e9030fefcc3: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div num rel 1e9030fefcc3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div num rel 1e9030fefcc3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div num rel 1e9030fefcc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockHorizDiv.lean#L118-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockHorizDiv.lean#L118-L129

import Mathlib
import Definitions.hex_c5.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockCoeffCycle
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice
import Definitions.hex_46.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockHorizDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockHorizDiv
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_num_rel_1e9030fefcc3 {x : Ix κ → Ω} {B : Matrix (Ix κ) (Ix κ) ℚ} {c : κ} {l : Ix κ → ℤ}
    (hsp : Submodule.span ℤ (Set.range x) ≤ Submodule.span ℤ (Set.range (matAct B x)))
    (hl : x ⟨(), c⟩ = ∑ j, (l j : Ω) * matAct B x j) (i₀ : κ) :
    X ⟨0, i₀⟩ * twoBlockNum l ∈ twoBlockIdeal x (matAct B x) ⊔ Ideal.span {twoBlockDen c} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockHorizDiv».«num_rel» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_num_rel_1e9030fefcc3
