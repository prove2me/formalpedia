-- Prove2me | Theorems.hex_aa.hex_89.Thm_GlobalTheory_T_fixed_mem_range_fractionFieldMap_galoisInvariants
-- name    : GlobalTheory.T.fixed_mem_range_fractionFieldMap_galoisInvariants
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:51:49.341767+00:00
-- url     : https://prove2.me/theorems/aa893110-212c-5bbe-be2c-17bbb22c863d
-- title:
--   T: fixed mem range fraction Field Map galois Invariants
-- statement:
--   The T construction uses the fixed mem range fraction Field Map galois Invariants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FixedMemRangeFractionFieldMapGaloisInvariantsStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FixedMemRangeFractionFieldMapGaloisInvariantsStatement.lean#L10-L11

import Mathlib
import Definitions.hex_72.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedMemRangeFractionFieldMapGaloisInvariants
import Definitions.hex_d2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracMapAlgebraMap
import Definitions.hex_a8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedMemRangeFractionFieldMapGaloisInvariantsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.GenDesc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fixed_mem_range_fractionFieldMap_galoisInvariants : ∀ (R R' : Type) [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] (ρ : R →+* R') (hρ : Function.Injective ρ), IsGal ρ → ∀ y : FractionRing R', (∀ σ : Gal ρ, fracAut σ.1 y = y) → y ∈ (fracMap ρ hρ).range := by sorry
