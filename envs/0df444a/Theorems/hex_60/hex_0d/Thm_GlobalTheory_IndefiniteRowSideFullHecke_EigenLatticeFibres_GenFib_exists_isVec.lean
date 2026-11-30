-- Prove2me | Theorems.hex_60.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EigenLatticeFibres_GenFib_exists_isVec
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeFibres.GenFib.exists_isVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:12:15.487098+00:00
-- url     : https://prove2.me/theorems/600daa8d-4668-546a-bbe9-5ef324d66248
-- title:
--   Gen Fib: exists is Vec
-- statement:
--   The Gen Fib construction uses the exists is Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/EigenLatticeFibres.lean#L150-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/EigenLatticeFibres.lean#L150-L157

import Mathlib
import Definitions.hex_65.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CMCurveHermitianForms
import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_92.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_EigenLatticeFibres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeFibres
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.CMCurveHermitianForms
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeFibres.GenFib.exists_isVec {t : SAB H (Sp (𝓞 K))} (F : GenFib t) (c : Fin F.g → K) : ∃ x, F.IsVec c x := by sorry
