-- Prove2me | Theorems.hex_c3.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_PureOrth_sesq_eq_zero_of_opposite_pure
-- name    : GlobalTheory.CompanionTheory.Ar.PureOrth.sesq_eq_zero_of_opposite_pure
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:20:02.23623+00:00
-- url     : https://prove2.me/theorems/c3678f56-b835-5402-b337-1b491725b06c
-- title:
--   Pure Orth: sesq eq zero of opposite pure
-- statement:
--   The Pure Orth construction uses the sesq eq zero of opposite pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PureTypeLatticesOrthogonal.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PureTypeLatticesOrthogonal.lean#L11-L12

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_2d.hex_95.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_PureTypeLatticesOrthogonal
import Definitions.hex_fc.hex_89.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PureTypeLatticesOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PureOrth

theorem GlobalTheory.CompanionTheory.Ar.PureOrth.sesq_eq_zero_of_opposite_pure : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (P : D.La →+ (Fin g → ℂ)) (hP : IsPeriod D ty P) (a b : D.La), a ∈ PureType.lat hP (sgnRt H true) → b ∈ PureType.lat hP (sgnRt H false) → sesq D a b = 0 ∧ sesq D b a = 0 := by sorry
