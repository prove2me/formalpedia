-- Prove2me | Theorems.hex_c4.hex_36.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_veroneseMetric_conj_pow_eq_430a84c2268c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_veroneseMetric_conj_pow_eq_430a84c2268c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T02:34:57.97367+00:00
-- url     : https://prove2.me/theorems/c4368d4d-ee3e-5a72-b5e1-f0f24323faa1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono veronese Metric conj pow eq 430a84c2268c: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono veronese Metric co
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono veronese Metric conj pow eq 430a84c2268c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono veronese Metric conj pow eq 430a84c2268c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGramMono.lean#L137-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGramMono.lean#L137-L139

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_veroneseMetric_conj_pow_eq_430a84c2268c (w : Fin (D + 1) → ℂ) (n : ℕ) :
    (Veronese.metric D).ρ (conjPt (Veronese.map D w)) ^ (2 * n) = norm2 w ^ (2 * (2 * n)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseGramMono».«veroneseMetric_conj_pow_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_veroneseMetric_conj_pow_eq_430a84c2268c
