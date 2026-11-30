-- Prove2me | Theorems.hex_db.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_HodgeBasic_exists_integral_multiple_of_injective
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeBasic.exists_integral_multiple_of_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:47:32.386918+00:00
-- url     : https://prove2.me/theorems/db49e5e6-985e-54e6-ad58-5188ebdb4581
-- title:
--   Hodge Basic: exists integral multiple of injective
-- statement:
--   The Hodge Basic construction uses the exists integral multiple of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptInteriorGeneric.lean#L99-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptInteriorGeneric.lean#L99-L108

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_03.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceDecompositionInternalStatement
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_7b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeBasic
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped TensorProduct

theorem GlobalTheory.CompanionTheory.Ar.HodgeBasic.exists_integral_multiple_of_injective {O : Type} [CommRing O] {F : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ F] (β : O →+* F) (hβ : Function.Injective β) (u : F) :
    letI := β.toAlgebra
    ∃ a : O, a ≠ 0 ∧ _root_.IsIntegral O (a • u) := by sorry
