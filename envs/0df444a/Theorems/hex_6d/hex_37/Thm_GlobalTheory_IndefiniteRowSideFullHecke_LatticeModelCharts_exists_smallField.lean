-- Prove2me | Theorems.hex_6d.hex_37.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LatticeModelCharts_exists_smallField
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.LatticeModelCharts.exists_smallField
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:46:12.308113+00:00
-- url     : https://prove2.me/theorems/6d37f4c0-7f62-572a-8c18-953bc5295b0e
-- title:
--   Lattice Model Charts: exists small Field
-- statement:
--   The Lattice Model Charts construction uses the exists small Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/LatticeModelCharts.lean#L55-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/LatticeModelCharts.lean#L55-L79

import Mathlib
import Definitions.hex_d5.hex_cf.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_AbelianAt
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_4e.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LatticeModelCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.DIV.Cons NumberField
open scoped PowerSeries Cardinal
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LatticeModelCharts

theorem GlobalTheory.IndefiniteRowSideFullHecke.LatticeModelCharts.exists_smallField {p : ℕ} (F : CF p) (h : #F.C ≤ 𝔠) :
    ∃ (F' : SmallField p) (e : F'.toCF.C ≃+* F.C), ∀ x, ‖e x‖ = ‖x‖ := by sorry
