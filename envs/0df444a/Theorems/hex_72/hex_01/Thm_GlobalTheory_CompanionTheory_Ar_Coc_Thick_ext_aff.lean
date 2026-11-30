-- Prove2me | Theorems.hex_72.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_Coc_Thick_ext_aff
-- name    : GlobalTheory.CompanionTheory.Ar.Coc.Thick.ext_aff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:18:11.75968+00:00
-- url     : https://prove2.me/theorems/72017367-267b-5742-b18c-6a7e7330772d
-- title:
--   Thick: ext aff
-- statement:
--   The Thick construction uses the ext aff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PowerSeriesExpansionInDeltaUnique.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PowerSeriesExpansionInDeltaUnique.lean#L32-L36

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_15.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerSeriesExpansionInDeltaUnique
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc GlobalTheory.CompanionTheory.Ar.Coc.Thick
variable {Y Z : Scheme.{0}} (π : Y ⟶ Z) {n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Coc.Thick.ext_aff {U : Z.Opens} (s t : Γ(Z, U))
    (h : ∀ V : Z.Opens, IsAffineOpen V → ∀ hV : V ≤ U,
      (Z.presheaf.map (homOfLE hV).op).hom s = (Z.presheaf.map (homOfLE hV).op).hom t) : s = t := by sorry
