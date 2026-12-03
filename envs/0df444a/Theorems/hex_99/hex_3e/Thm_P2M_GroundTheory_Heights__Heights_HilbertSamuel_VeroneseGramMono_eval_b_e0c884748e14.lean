-- Prove2me | Theorems.hex_99.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_eval_b_e0c884748e14
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_eval_b_e0c884748e14
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T02:34:59.367599+00:00
-- url     : https://prove2.me/theorems/993e4612-621e-5d98-bc82-7061fcbafc2b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono eval b e0c884748e14: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono eval b e0c884748e14
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono eval b e0c884748e14 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono eval b e0c884748e14 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGramMono.lean#L105-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGramMono.lean#L105-L111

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_eval_b_e0c884748e14 {N : ℕ} (w : Fin (D + 1) → ℂ) (b : MvPolynomial (Ix (Veronese.Idx D)) ℚ)
    (c : Fin (Finset.Nat.antidiagonalTuple (D + 1) N).card → ℤ)
    (h : aeval (Veronese.x D) b = ∑ l, (c l : Veronese.Fld D) * ∏ i, Veronese.t D i ^ adtEnum D N l i) :
    eval (Veronese.map D w) (MvPolynomial.map (algebraMap ℚ ℂ) b) =
      ∑ l, (c l : ℂ) * ∏ i, w i ^ adtEnum D N l i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseGramMono».«eval_b» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_eval_b_e0c884748e14
