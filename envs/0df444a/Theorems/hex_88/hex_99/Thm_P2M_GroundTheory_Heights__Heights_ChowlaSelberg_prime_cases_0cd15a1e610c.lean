-- Prove2me | Theorems.hex_88.hex_99.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_prime_cases_0cd15a1e610c
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_prime_cases_0cd15a1e610c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:44.17425+00:00
-- url     : https://prove2.me/theorems/8899040d-7697-5e81-9571-eb746a39e2bf
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg prime cases 0cd15a1e610c: P2 M Ground Theory Heights  Heights Chowla Selberg prime cases 0cd15a1e610c
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg prime cases 0cd15a1e610c construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg prime cases 0cd15a1e610c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWIdealPrimes.lean#L86-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWIdealPrimes.lean#L86-L118

import Mathlib
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Definitions.hex_51.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrimes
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
open NumberField GroundTheory.Global.Quadratic
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_prime_cases_0cd15a1e610c {d : ℕ} (hd : d.Prime) (hdisc : discr K = -(d : ℤ))
    (𝔭 : Ideal (𝓞 K)) [h𝔭 : 𝔭.IsPrime] (h0 : 𝔭 ≠ ⊥) :
    (∃ a : 𝓞 K, 𝔭 = Ideal.span {a}) ∨
      ∃ p : ℕ, p.Prime ∧ Ideal.absNorm 𝔭 = p ∧ ∃ 𝔮 : Ideal (𝓞 K), 𝔮.IsPrime ∧
        Ideal.absNorm 𝔮 = p ∧ 𝔭 * 𝔮 = Ideal.span {(p : 𝓞 K)} ∧ 𝔮 ≠ 𝔭 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«prime_cases» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_prime_cases_0cd15a1e610c
