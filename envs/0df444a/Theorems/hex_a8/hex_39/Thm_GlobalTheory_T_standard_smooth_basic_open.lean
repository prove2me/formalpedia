-- Prove2me | Theorems.hex_a8.hex_39.Thm_GlobalTheory_T_standard_smooth_basic_open
-- name    : GlobalTheory.T.standard_smooth_basic_open
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:50:30.098692+00:00
-- url     : https://prove2.me/theorems/a8391106-2283-543f-a6c6-73cf45a49684
-- title:
--   T: standard smooth basic open
-- statement:
--   The T construction uses the standard smooth basic open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StandardSmoothBasicOpenStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StandardSmoothBasicOpenStatement.lean#L12-L13

import Mathlib
import Definitions.hex_8b.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StandardSmoothBasicOpen
import Mathlib
import Definitions.hex_45.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartPoint
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Definitions.hex_50.hex_38.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StandardSmoothBasicOpenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace valR)
open ReciprocityTheory.ChartRestriction.G.Geo.ResK
open GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.TuplePoint GlobalTheory.CompanionTheory.Ar.SncRes
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.standard_smooth_basic_open : ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Z : Scheme.{0}) (ζ : Sp Ω ⟶ Z) [IsDominant ζ] [IsReduced Z] (g : Z ⟶ Sp ℚ) (e : ℕ) (W : Z.Opens) (hW : IsAffineOpen W) (h : ⊤ ≤ ζ ⁻¹ᵁ W) (A : Subalgebra ℚ Ω) (hA : Set.range (valMap ζ W h).hom = A) (σ : Γ(Z, W)) (g₀ : A) (hg : (g₀ : Ω) = valR ζ W σ) [Algebra.IsStandardSmoothOfRelativeDimension e ℚ (Localization.Away g₀)], SmoothOfRelativeDimension e ((Z.basicOpen σ).ι ≫ g) := by sorry
