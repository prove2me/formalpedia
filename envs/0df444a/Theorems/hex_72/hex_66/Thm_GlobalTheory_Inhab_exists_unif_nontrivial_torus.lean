-- Prove2me | Theorems.hex_72.hex_66.Thm_GlobalTheory_Inhab_exists_unif_nontrivial_torus
-- name    : GlobalTheory.Inhab.exists_unif_nontrivial_torus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:44:48.796494+00:00
-- url     : https://prove2.me/theorems/7266b7e4-8f6c-5021-9379-bd37795169f7
-- title:
--   Inhab: exists unif nontrivial torus
-- statement:
--   The Inhab construction uses the exists unif nontrivial torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsUnifNontrivialTorus.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsUnifNontrivialTorus.lean#L16-L20

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_7f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPelUnifTorsionIsoNontrivial
import Definitions.hex_9b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliPartOne
import Definitions.hex_3b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnifNontrivialTorus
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
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.Inhab

theorem GlobalTheory.Inhab.exists_unif_nontrivial_torus : (∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E) (H : Host E) (t : SAB H (Sp (PowerSeries ℂ))) (P : PELUnif (Ideal.span {PowerSeries.X}) t), P.TorsionIso ∧ Nontrivial P.D.toPre.X) ∧ ∃ (D : Out.DegData (PowerSeries ℂ) (Ideal.span {PowerSeries.X})) (A : Out.PolAV (Spec (CommRingCat.of (FractionRing (PowerSeries ℂ))))) (G : Over (Spec (CommRingCat.of (PowerSeries ℂ)))) (_ : GrpObj G) (_ : IsCommMonObj G), IsSemiAbelian G ∧ Nontrivial D.toPre.X ∧ Nonempty (Out.Unif (Ideal.span {PowerSeries.X}) D A G) := by sorry
