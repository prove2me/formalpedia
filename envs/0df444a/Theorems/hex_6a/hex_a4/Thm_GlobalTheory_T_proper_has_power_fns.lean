-- Prove2me | Theorems.hex_6a.hex_a4.Thm_GlobalTheory_T_proper_has_power_fns
-- name    : GlobalTheory.T.proper_has_power_fns
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:25:21.61192+00:00
-- url     : https://prove2.me/theorems/6aa4b1d4-1705-5c0f-b01a-32639c50abc3
-- title:
--   T: proper has power fns
-- statement:
--   The T construction uses the proper has power fns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperHasPowerFnsStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperHasPowerFnsStatement.lean#L12-L13

import Mathlib
import Definitions.hex_1b.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperHasPowerFns
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_40.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_QQuasiCompact
import Definitions.hex_c5.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperHasPowerFnsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.proper_has_power_fns : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (k : Type) [Field k] [IsAlgClosed k] (tB : SAB H (Sp k)), IsProper tB.G.hom → PowFns tB := by sorry
