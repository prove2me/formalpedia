-- Prove2me | Theorems.hex_b3.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MixedKleimanLow_exists_monomial_9b2f4d01d864
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_MixedKleimanLow_exists_monomial_9b2f4d01d864
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:10:02.369349+00:00
-- url     : https://prove2.me/theorems/b3ea385e-054d-5a68-8fb3-a145bfb50724
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Mixed Kleiman Low exists monomial 9b2f4d01d864: P2 M Ground Theory Heights  Heights Hilbert Samuel Mixed Kleiman Low exists monomial 9b2f4d01d864
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Mixed Kleiman Low exists monomial 9b2f4d01d864 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Mixed Kleiman Low exists monomial 9b2f4d01d864 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMixedKleimanLow.lean#L15-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMixedKleimanLow.lean#L15-L33

import Mathlib
import Definitions.hex_b1.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMixedKleimanLow
import Definitions.hex_9b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsIntegralAgainstPositive
import Definitions.hex_37.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArithVarZero
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_b7.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMixedKleimanLow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_MixedKleimanLow_exists_monomial_9b2f4d01d864 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    (P : Ideal (MRing ι)) (hP : P.IsPrime) (hrel : IsRelevant P) (a : K → ℕ) :
    ∃ μ : (Σ k, ι k) →₀ ℕ, (∀ k, ∑ i, μ ⟨k, i⟩ = a k) ∧ (monomial μ 1 : MRing ι) ∉ P ∧
      IsMultiHomog (monomial μ 1 : MRing ι) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«MixedKleimanLow».«exists_monomial» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_MixedKleimanLow_exists_monomial_9b2f4d01d864
