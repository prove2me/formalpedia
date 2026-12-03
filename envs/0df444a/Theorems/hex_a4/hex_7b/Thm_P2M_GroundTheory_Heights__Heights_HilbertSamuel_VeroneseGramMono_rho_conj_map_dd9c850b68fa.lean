-- Prove2me | Theorems.hex_a4.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_rho_conj_map_dd9c850b68fa
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_rho_conj_map_dd9c850b68fa
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T02:34:57.786788+00:00
-- url     : https://prove2.me/theorems/a47b98ef-536d-5299-a1d0-17345e84f48e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono rho conj map dd9c850b68fa: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono rho conj map dd9c850b68fa
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono rho conj map dd9c850b68fa construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono rho conj map dd9c850b68fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGramMono.lean#L62-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGramMono.lean#L62-L68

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_rho_conj_map_dd9c850b68fa (w : Fin (D + 1) → ℂ) :
    (Veronese.metric D).ρ (conjPt (Veronese.map D w)) = normSq2 w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseGramMono».«rho_conj_map» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_rho_conj_map_dd9c850b68fa
