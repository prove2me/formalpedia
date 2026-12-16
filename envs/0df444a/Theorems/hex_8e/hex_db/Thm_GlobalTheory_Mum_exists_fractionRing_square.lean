-- Prove2me | Theorems.hex_8e.hex_db.Thm_GlobalTheory_Mum_exists_fractionRing_square
-- name    : GlobalTheory.Mum.exists_fractionRing_square
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:56:41.980915+00:00
-- url     : https://prove2.me/theorems/8edbc44e-e46a-5695-a8f3-688076806347
-- title:
--   Mum: exists fraction Ring square
-- statement:
--   The Mum construction uses the exists fraction Ring square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpansionSecondScalarDeterminedOfNonzero.lean#L149-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpansionSecondScalarDeterminedOfNonzero.lean#L149-L155

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_bd.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_HrelPf
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntFamPull
import Definitions.hex_8e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MixedCrossIdentityGenericFibre
import Definitions.hex_f5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationBaseChange
import Definitions.hex_01.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionSecondScalarDeterminedOfNonzero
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
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.exists_fractionRing_square {R W : Type} [CommRing R] [IsDomain R] [CommRing W] [IsDomain W] (φ : R →+* W) (h : Function.Injective φ) :
    ∃ ψ : FractionRing R →+* FractionRing W, jK W ≫ spMap φ = spMap ψ ≫ jK R := by sorry
