-- Prove2me | Theorems.hex_56.hex_88.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntNumComponents_mem_minimalPrimes_iInf_iff_eeaa22ff60d3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntNumComponents_mem_minimalPrimes_iInf_iff_eeaa22ff60d3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:25:17.333288+00:00
-- url     : https://prove2.me/theorems/56881d52-fd45-46e2-94f8-7fd2434d9893
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Int Num Components mem minimal Primes i Inf iff eeaa22ff60d3: P2 M Ground Theory Heights  Heights Hilbert Samuel Int Num Components mem minimal Prime
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Int Num Components mem minimal Primes i Inf iff eeaa22ff60d3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Int Num Components mem minimal Primes i Inf iff eeaa22ff60d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PIntNumComponents.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PIntNumComponents.lean#L17-L33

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntNumComponents_mem_minimalPrimes_iInf_iff_eeaa22ff60d3 {A : Type*} [CommRing A] {J₀ : Ideal A} {S : Finset (Ideal A)}
    (hS : ∀ W ∈ S, W ∈ J₀.minimalPrimes) (Z : Ideal A) :
    Z ∈ (⨅ W ∈ S, W).minimalPrimes ↔ Z ∈ S := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«IntNumComponents».«mem_minimalPrimes_iInf_iff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntNumComponents_mem_minimalPrimes_iInf_iff_eeaa22ff60d3
