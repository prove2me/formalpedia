-- Prove2me | Theorems.hex_9b.hex_ef.Thm_GlobalTheory_T_pure_type_lattices_orthogonal
-- name    : GlobalTheory.T.pure_type_lattices_orthogonal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:01:58.101773+00:00
-- url     : https://prove2.me/theorems/9bef709b-3199-54c1-8202-418fd2261f26
-- title:
--   T: pure type lattices orthogonal
-- statement:
--   The T construction uses the pure type lattices orthogonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PureTypeLatticesOrthogonalStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PureTypeLatticesOrthogonalStatement.lean#L9-L10

import Mathlib
import Definitions.hex_fc.hex_89.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PureTypeLatticesOrthogonal
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_45.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PureTypeLatticesOrthogonalStatement
import Theorems.hex_fc.hex_7c.Thm_PositivityTheory_Xgf_pure_type_lattices_orthogonal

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pure_type_lattices_orthogonal : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (P : D.La →+ (Fin g → ℂ)) (hP : IsPeriod D ty P) (a b : D.La), a ∈ PureType.lat hP (sgnRt H true) → b ∈ PureType.lat hP (sgnRt H false) → sesq D a b = 0 ∧ sesq D b a = 0 := by sorry
