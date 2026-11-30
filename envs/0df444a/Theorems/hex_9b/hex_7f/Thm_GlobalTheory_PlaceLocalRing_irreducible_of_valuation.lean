-- Prove2me | Theorems.hex_9b.hex_7f.Thm_GlobalTheory_PlaceLocalRing_irreducible_of_valuation
-- name    : GlobalTheory.PlaceLocalRing.irreducible_of_valuation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:32:14.828189+00:00
-- url     : https://prove2.me/theorems/9b7f20f4-6f7e-57dd-af1b-7b5a45902c08
-- title:
--   Place Local Ring: irreducible of valuation
-- statement:
--   The Place Local Ring construction uses the irreducible of valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamificationBoundOverDvr.lean#L46-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamificationBoundOverDvr.lean#L46-L73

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

theorem GlobalTheory.PlaceLocalRing.irreducible_of_valuation (hinj : Function.Injective β)
    (hr : ∀ x : K, x ∈ Set.range β ↔ la.valuation K x ≤ 1)
    {π : O} (hp : la.valuation K (β π) = WithZero.exp (-1 : ℤ)) : Irreducible π := by sorry
