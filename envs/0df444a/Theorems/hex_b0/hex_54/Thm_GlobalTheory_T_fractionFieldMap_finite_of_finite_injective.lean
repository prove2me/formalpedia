-- Prove2me | Theorems.hex_b0.hex_54.Thm_GlobalTheory_T_fractionFieldMap_finite_of_finite_injective
-- name    : GlobalTheory.T.fractionFieldMap_finite_of_finite_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:57:24.512414+00:00
-- url     : https://prove2.me/theorems/b0546e68-b154-5046-ac30-47f5a80f5869
-- title:
--   T: fraction Field Map finite of finite injective
-- statement:
--   The T construction uses the fraction Field Map finite of finite injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FractionFieldMapFiniteOfFiniteInjectiveStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FractionFieldMapFiniteOfFiniteInjectiveStatement.lean#L10-L11

import Mathlib
import Definitions.hex_ae.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionFieldMapFiniteOfFiniteInjective
import Definitions.hex_d2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracMapAlgebraMap
import Definitions.hex_f0.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionFieldMapFiniteOfFiniteInjectiveStatement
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

theorem GlobalTheory.T.fractionFieldMap_finite_of_finite_injective : ∀ (R R' : Type) [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] (ρ : R →+* R') (hρ : Function.Injective ρ), ρ.Finite → (fracMap ρ hρ).Finite := by sorry
