-- Prove2me | Theorems.hex_66.hex_75.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_veroneseMetric_pow_eq_5482b48315c5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_veroneseMetric_pow_eq_5482b48315c5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T02:34:57.708334+00:00
-- url     : https://prove2.me/theorems/667501a3-66a0-55b8-9cc0-9c1375e716a0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono veronese Metric pow eq 5482b48315c5: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono veronese Metric pow eq
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono veronese Metric pow eq 5482b48315c5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono veronese Metric pow eq 5482b48315c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGramMono.lean#L133-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGramMono.lean#L133-L135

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_veroneseMetric_pow_eq_5482b48315c5 (w : Fin (D + 1) → ℂ) (n : ℕ) :
    (Veronese.metric D).ρ (Veronese.map D w) ^ (2 * n) = norm2 w ^ (2 * (2 * n)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseGramMono».«veroneseMetric_pow_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_veroneseMetric_pow_eq_5482b48315c5
