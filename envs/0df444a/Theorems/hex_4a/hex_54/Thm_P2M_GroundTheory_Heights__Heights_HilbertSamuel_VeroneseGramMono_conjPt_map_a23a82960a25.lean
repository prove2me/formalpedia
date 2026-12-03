-- Prove2me | Theorems.hex_4a.hex_54.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_conjPt_map_a23a82960a25
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_conjPt_map_a23a82960a25
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T02:35:00.288525+00:00
-- url     : https://prove2.me/theorems/4a543f61-daa7-5a5c-8069-907d68522492
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono conj Pt map a23a82960a25: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono conj Pt map a23a82960a25
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono conj Pt map a23a82960a25 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono conj Pt map a23a82960a25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGramMono.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGramMono.lean#L70-L73

import Mathlib
import Definitions.hex_9b.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsVeroneseChiParts
import Definitions.hex_a7.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_IntegralMonoInnerEqZero
import Definitions.hex_a6.hex_34.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStD
import Definitions.hex_e8.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseGramMono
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory
open GroundTheory.Heights₂.Heights.SectionsLatticeFS.L2MonomialOrthogonality
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseGramMono
variable {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_conjPt_map_a23a82960a25 (w : Fin (D + 1) → ℂ) :
    conjPt (Veronese.map D w) = Veronese.map D (fun i => starRingEnd ℂ (w i)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseGramMono».«conjPt_map» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_conjPt_map_a23a82960a25
