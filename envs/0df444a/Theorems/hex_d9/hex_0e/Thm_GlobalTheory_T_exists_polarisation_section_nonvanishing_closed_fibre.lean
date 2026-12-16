-- Prove2me | Theorems.hex_d9.hex_0e.Thm_GlobalTheory_T_exists_polarisation_section_nonvanishing_closed_fibre
-- name    : GlobalTheory.T.exists_polarisation_section_nonvanishing_closed_fibre
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:35:01.823677+00:00
-- url     : https://prove2.me/theorems/d90ebca6-6f65-5c2f-91d9-391ae9722d35
-- title:
--   T: exists polarisation section nonvanishing closed fibre
-- statement:
--   The T construction uses the exists polarisation section nonvanishing closed fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolarisationSectionNonvanishingClosedFibreStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolarisationSectionNonvanishingClosedFibreStatement.lean#L12-L13

import Mathlib
import Definitions.hex_22.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarisationSectionNonvanishingClosedFibre
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_52.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarisationSectionNonvanishingClosedFibreStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_polarisation_section_nonvanishing_closed_fibre : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], GlobalTheory.Mum.Base R → ∀ t : SAB H (Sp R), Nonempty (PELUnif (IsLocalRing.maximalIdeal R) t) → ∃ σ : SecAt t.G t.PP.L (𝟙 (Sp R)), NZ t.G t.PP.L (𝟙 (Sp R)) σ := by sorry
