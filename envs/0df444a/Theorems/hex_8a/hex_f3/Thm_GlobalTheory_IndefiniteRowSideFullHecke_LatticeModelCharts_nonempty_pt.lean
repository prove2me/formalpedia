-- Prove2me | Theorems.hex_8a.hex_f3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LatticeModelCharts_nonempty_pt
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.LatticeModelCharts.nonempty_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:39:27.766134+00:00
-- url     : https://prove2.me/theorems/8af3b6e2-a491-50e8-af55-f0bbaf646670
-- title:
--   Lattice Model Charts: nonempty pt
-- statement:
--   The Lattice Model Charts construction uses the nonempty pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/LatticeModelCharts.lean#L367-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/LatticeModelCharts.lean#L367-L380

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
attribute [instance] OLam.cr OLam.dom OLam.dvr OLam.alg OLam.fin
variable {p : ℕ} [Fact p.Prime]
attribute [instance] DVRing.cr DVRing.dom DVRing.dvr DVRing.cpl

theorem GlobalTheory.IndefiniteRowSideFullHecke.LatticeModelCharts.nonempty_pt (p : ℕ) [Fact p.Prime] : Nonempty (Model.base (OLam.padic p)).Pt := by sorry
