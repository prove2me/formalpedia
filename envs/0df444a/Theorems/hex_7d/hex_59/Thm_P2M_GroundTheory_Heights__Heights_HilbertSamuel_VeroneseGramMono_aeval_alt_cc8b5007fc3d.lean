-- Prove2me | Theorems.hex_7d.hex_59.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_aeval_alt_cc8b5007fc3d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_aeval_alt_cc8b5007fc3d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T02:35:03.242101+00:00
-- url     : https://prove2.me/theorems/7d5942ef-35c3-5158-a028-c9693e768dc9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono aeval alt cc8b5007fc3d: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono aeval alt cc8b5007fc3d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono aeval alt cc8b5007fc3d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono aeval alt cc8b5007fc3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGramMono.lean#L78-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGramMono.lean#L78-L88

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_aeval_alt_cc8b5007fc3d (f : MvPolynomial (Ix (Veronese.Idx D)) ℚ) :
    aeval (Veronese.x D) f = algebraMap (MvPolynomial (Fin (D + 1)) ℚ) (Veronese.Fld D) (phi D f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseGramMono».«aeval_alt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_aeval_alt_cc8b5007fc3d
