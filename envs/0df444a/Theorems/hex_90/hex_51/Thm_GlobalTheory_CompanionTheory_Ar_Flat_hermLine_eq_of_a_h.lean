-- Prove2me | Theorems.hex_90.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_Flat_hermLine_eq_of_a_h
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.hermLine_eq_of_a_h
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:50:06.930157+00:00
-- url     : https://prove2.me/theorems/90517809-f8f1-52ff-bb2c-b4ae13bfdba5
-- title:
--   Flat: herm Line eq of a h
-- statement:
--   The Flat construction uses the herm Line eq of a h property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IntersectionFamilyFlatTwist.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IntersectionFamilyFlatTwist.lean#L16-L20

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_1f.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDerived
import Definitions.hex_2b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointExistsUniqueEmbeddingStatement
import Definitions.hex_cd.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitSectionDivisorEqStatement
import Definitions.hex_9f.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_VerticalStatementHoldsStatement
import Definitions.hex_1d.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatHermUnitSectionAvoidStatement
import Definitions.hex_83.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionFamilyFlatTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.hermLine_eq_of_a_h {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {A B : HermLine ι}
    (ha : A.a = B.a) (hh : A.h = B.h) : A = B := by sorry
