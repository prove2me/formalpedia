-- Prove2me | Theorems.hex_d3.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_intCast_not_mem_69cbd3301284
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_intCast_not_mem_69cbd3301284
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:18:05.032228+00:00
-- url     : https://prove2.me/theorems/d39a5b73-cc16-5826-9af7-c1aeae09098b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div int Cast not mem 69cbd3301284: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div int Cast not mem 69cbd33012
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div int Cast not mem 69cbd3301284 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div int Cast not mem 69cbd3301284 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockHorizDiv.lean#L81-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockHorizDiv.lean#L81-L88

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_intCast_not_mem_69cbd3301284 {ι : Fin 2 → Type} [∀ k, Fintype (ι k)] {Q : Ideal (MRing ι)} (hQ : IsHorizontal Q) {d : ℤ}
    (hd : d ≠ 0) : (d : MRing ι) ∉ Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockHorizDiv».«intCast_not_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_intCast_not_mem_69cbd3301284
