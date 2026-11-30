-- Prove2me | Theorems.hex_9c.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_Coc_X_pow_dvd_of_mem
-- name    : GlobalTheory.CompanionTheory.Ar.Coc.X_pow_dvd_of_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:14:58.213305+00:00
-- url     : https://prove2.me/theorems/9c81c728-2532-549d-8a5c-ed09c71dc0b3
-- title:
--   Coc: X pow dvd of mem
-- statement:
--   The Coc construction uses the X pow dvd of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DeltaExpansionRestriction.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DeltaExpansionRestriction.lean#L16-L30

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_42.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DeltaExpansionRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc
variable (B : Type) [CommRing B] (p : ℕ)

theorem GlobalTheory.CompanionTheory.Ar.Coc.X_pow_dvd_of_mem {P : MvPolynomial Unit B} (hP : P ∈ orig B Unit ^ (p + 1)) :
    (Polynomial.X : Polynomial B) ^ (p + 1) ∣ MvPolynomial.aeval (fun _ : Unit => (Polynomial.X : Polynomial B)) P := by sorry
