-- Prove2me | Theorems.hex_a3.hex_07.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_sum_wt_mul_0a515696309e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_sum_wt_mul_0a515696309e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T02:34:58.059894+00:00
-- url     : https://prove2.me/theorems/a307d15a-09b9-5545-9cb6-759f1bad817b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono sum wt mul 0a515696309e: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono sum wt mul 0a515696309e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono sum wt mul 0a515696309e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono sum wt mul 0a515696309e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGramMono.lean#L18-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGramMono.lean#L18-L48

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_sum_wt_mul_0a515696309e (a : Fin (D + 1) → ℝ) :
    ∑ q : Ix (Veronese.Idx D), Veronese.wt q * (a q.2.1.1 * a q.2.1.2) = (∑ i, a i) ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseGramMono».«sum_wt_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_sum_wt_mul_0a515696309e
