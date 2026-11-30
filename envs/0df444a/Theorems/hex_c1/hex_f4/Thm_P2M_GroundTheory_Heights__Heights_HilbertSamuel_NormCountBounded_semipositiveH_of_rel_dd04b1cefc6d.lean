-- Prove2me | Theorems.hex_c1.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_semipositiveH_of_rel_dd04b1cefc6d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_semipositiveH_of_rel_dd04b1cefc6d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:24:36.080806+00:00
-- url     : https://prove2.me/theorems/c1f40e1c-3def-523c-9c65-09a1bc5920d0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded semipositive H of rel dd04b1cefc6d: P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded semipositive H of rel dd
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded semipositive H of rel dd04b1cefc6d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded semipositive H of rel dd04b1cefc6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CharacterNondegenerate.lean#L111-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CharacterNondegenerate.lean#L111-L114

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e1.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBirationalCoordinates
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.NormCountBounded

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_semipositiveH_of_rel_dd04b1cefc6d {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {P0 P : Ideal (MRing ι)} {A : HermLine ι} (hle : P0 ≤ P) (h : IsSemipositiveRel P0 P A) :
    IsSemipositiveH P A := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NormCountBounded».«semipositiveH_of_rel» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_semipositiveH_of_rel_dd04b1cefc6d
