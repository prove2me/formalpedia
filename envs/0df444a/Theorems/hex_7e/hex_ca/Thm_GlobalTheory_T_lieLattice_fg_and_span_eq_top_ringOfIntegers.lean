-- Prove2me | Theorems.hex_7e.hex_ca.Thm_GlobalTheory_T_lieLattice_fg_and_span_eq_top_ringOfIntegers
-- name    : GlobalTheory.T.lieLattice_fg_and_span_eq_top_ringOfIntegers
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:41:53.839796+00:00
-- url     : https://prove2.me/theorems/7ecaeb65-20e2-586d-a180-96658770b9ca
-- title:
--   T: lie Lattice fg and span eq top ring Of Integers
-- statement:
--   The T construction uses the lie Lattice fg and span eq top ring Of Integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LieLatticeFgAndSpanEqTopRingOfIntegersStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LieLatticeFgAndSpanEqTopRingOfIntegersStatement.lean#L10-L11

import Mathlib
import Definitions.hex_0f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeFgAndSpanEqTopRingOfIntegers
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_a0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeFgAndSpanEqTopRingOfIntegersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lieLattice_fg_and_span_eq_top_ringOfIntegers : ∀ (K : Type) [Field K] [NumberField K] (P : Out.PolAV (Sp (𝓞 K))) (F : GenFib P), F.lieLat.FG ∧ Submodule.span K (F.lieLat : Set (Fin F.P₀.g → K)) = ⊤ := by sorry
