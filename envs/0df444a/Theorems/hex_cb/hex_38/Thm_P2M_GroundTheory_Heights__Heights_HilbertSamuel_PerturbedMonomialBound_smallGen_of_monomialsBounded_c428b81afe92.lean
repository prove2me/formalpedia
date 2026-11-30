-- Prove2me | Theorems.hex_cb.hex_38.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbedMonomialBound_smallGen_of_monomialsBounded_c428b81afe92
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbedMonomialBound_smallGen_of_monomialsBounded_c428b81afe92
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:23:35.263372+00:00
-- url     : https://prove2.me/theorems/cb38e66f-2663-5f3e-9490-5162bd8e925d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Perturbed Monomial Bound small Gen of monomials Bounded c428b81afe92: P2 M Ground Theory Heights  Heights Hilbert Samuel Perturbed Monomial Bound sma
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Perturbed Monomial Bound small Gen of monomials Bounded c428b81afe92 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Perturbed Monomial Bound small Gen of monomials Bounded c428b81afe92 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPerturbMonomial.lean#L33-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPerturbMonomial.lean#L33-L70

import Mathlib
import Definitions.hex_51.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturbMonomial
import Definitions.hex_f9.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegAmple
import Definitions.hex_90.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallGenTwist
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbSemipos
import Definitions.hex_c2.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbMonomial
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBoundedMul SmallGenTwist
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PerturbedMonomialBound
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbedMonomialBound_smallGen_of_monomialsBounded_c428b81afe92 (y : (Σ k, ι k) → Ω) (A : HermLine ι) (a : K → ℕ)
    (ha : A.a = fun k => (a k : ℤ)) (hB : MonomialsBounded (mCoordIdeal y) A a) : SmallGen y A := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PerturbedMonomialBound».«smallGen_of_monomialsBounded» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbedMonomialBound_smallGen_of_monomialsBounded_c428b81afe92
