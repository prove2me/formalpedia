-- Prove2me | Theorems.hex_53.hex_69.Thm_GlobalTheory_PlaceLocalRing_exists_unit
-- name    : GlobalTheory.PlaceLocalRing.exists_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:59:29.926306+00:00
-- url     : https://prove2.me/theorems/53698660-5137-5540-97fa-98bcdb72b988
-- title:
--   Place Local Ring: exists unit
-- statement:
--   The Place Local Ring construction uses the exists unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamificationBoundOverDvr.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamificationBoundOverDvr.lean#L13-L21

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_09.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationBoundOverDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FactorDepth
open GlobalTheory GlobalTheory.PlaceLocalRing
variable {K : Type} [Field K] [NumberField K] {la : HeightOneSpectrum (𝓞 K)} {O : Type} [CommRing O] {β : O →+* K}

theorem GlobalTheory.PlaceLocalRing.exists_unit (hinj : Function.Injective β) (hr : ∀ x : K, x ∈ Set.range β ↔ la.valuation K x ≤ 1)
    {x : K} (hx : la.valuation K x = 1) : ∃ u : Oˣ, β u = x := by sorry
