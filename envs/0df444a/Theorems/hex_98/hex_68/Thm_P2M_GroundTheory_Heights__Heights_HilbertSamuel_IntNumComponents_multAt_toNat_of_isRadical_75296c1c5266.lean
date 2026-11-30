-- Prove2me | Theorems.hex_98.hex_68.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntNumComponents_multAt_toNat_of_isRadical_75296c1c5266
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntNumComponents_multAt_toNat_of_isRadical_75296c1c5266
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:22:44.777672+00:00
-- url     : https://prove2.me/theorems/98689242-8f8d-568e-bb5c-4acb2fb9364e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Int Num Components mult At to Nat of is Radical 75296c1c5266: P2 M Ground Theory Heights  Heights Hilbert Samuel Int Num Components mult At to Nat of
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Int Num Components mult At to Nat of is Radical 75296c1c5266 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Int Num Components mult At to Nat of is Radical 75296c1c5266 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PIntNumComponents.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PIntNumComponents.lean#L42-L49

import Mathlib
import Definitions.hex_6c.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsIntNumComponents
import Definitions.hex_e6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturb
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_03.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterPCProof
import Definitions.hex_7c.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntNumComponents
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.IntNumComponents

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntNumComponents_multAt_toNat_of_isRadical_75296c1c5266 {K : Type*} {ι : K → Type*} {J W : Ideal (MvPolynomial (Σ k, ι k) ℂ)}
    [W.IsPrime] (hJ : J.IsRadical) (hW : W ∈ J.minimalPrimes) : (NumbersDVR.multAt J W).toNat = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«IntNumComponents».«multAt_toNat_of_isRadical» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntNumComponents_multAt_toNat_of_isRadical_75296c1c5266
