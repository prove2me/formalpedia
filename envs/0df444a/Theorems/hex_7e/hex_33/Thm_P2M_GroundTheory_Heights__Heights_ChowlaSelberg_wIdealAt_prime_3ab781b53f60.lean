-- Prove2me | Theorems.hex_7e.hex_33.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_wIdealAt_prime_3ab781b53f60
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_wIdealAt_prime_3ab781b53f60
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:13:27.974561+00:00
-- url     : https://prove2.me/theorems/7e33849d-9829-5f8e-a32e-43a629ccda72
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg w Ideal At prime 3ab781b53f60: P2 M Ground Theory Heights  Heights Chowla Selberg w Ideal At prime 3ab781b53f60
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg w Ideal At prime 3ab781b53f60 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg w Ideal At prime 3ab781b53f60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWIdeal.lean#L171-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWIdeal.lean#L171-L189

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_4c.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealField
import Definitions.hex_51.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrimes
import Definitions.hex_37.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrincipal
import Definitions.hex_38.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_wIdealAt_prime_3ab781b53f60 [Algebra.IsQuadraticExtension ℚ K] {S : PrimeDiscriminant K}
    [IsTotallyComplex K] (hC : WCocycle.Statement S) (hU : WUnitOffPrime.Statement S)
    (σ : K →+* ℂ) (L : PeriodPair) (hL : latticeEnd L = cmRing σ) (𝔭 : (Ideal (𝓞 K))⁰)
    (h𝔭 : (𝔭 : Ideal (𝓞 K)).IsPrime) : WIdealAt σ L 𝔭 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«wIdealAt_prime» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_wIdealAt_prime_3ab781b53f60
