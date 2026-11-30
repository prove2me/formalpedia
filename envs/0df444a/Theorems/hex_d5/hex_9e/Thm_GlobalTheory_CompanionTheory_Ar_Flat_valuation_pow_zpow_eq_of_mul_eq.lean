-- Prove2me | Theorems.hex_d5.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_valuation_pow_zpow_eq_of_mul_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.valuation_pow_zpow_eq_of_mul_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:56:20.341363+00:00
-- url     : https://prove2.me/theorems/d59e7091-50ef-422a-b23f-070f937852c8
-- title:
--   Flat: valuation pow zpow eq of mul eq
-- statement:
--   The Flat construction uses the valuation pow zpow eq of mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/IntegralClosurePlaceRingsData.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/IntegralClosurePlaceRingsData.lean#L14-L22

import Mathlib
import Definitions.hex_e4.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsPowPrincipal
import Definitions.hex_55.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IntegralClosurePlaceRingsData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.valuation_pow_zpow_eq_of_mul_eq {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {π α : F} {n k : ℤ} {m M : ℕ} (hπ : v.valuation F π = WithZero.exp (-1 : ℤ))
    (hα : v.valuation F α = WithZero.exp (-k)) (h : n * M = m * k) :
    v.valuation F ((π ^ n) ^ M) = v.valuation F (α ^ m) := by sorry
