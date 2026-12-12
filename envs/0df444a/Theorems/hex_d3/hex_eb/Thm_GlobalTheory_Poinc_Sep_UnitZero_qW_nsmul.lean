-- Prove2me | Theorems.hex_d3.hex_eb.Thm_GlobalTheory_Poinc_Sep_UnitZero_qW_nsmul
-- name    : GlobalTheory.Poinc.Sep.UnitZero.qW_nsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:57:54.016312+00:00
-- url     : https://prove2.me/theorems/d3ebec96-6bc0-51a3-aa6b-d18cb09390d9
-- title:
--   Unit Zero: q W nsmul
-- statement:
--   The Unit Zero construction uses the q W nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierTermSystemIndexZeroCoefficientApprox.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierTermSystemIndexZeroCoefficientApprox.lean#L17-L23

import Mathlib
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_0f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedLatticeQuadraticSumGeDiagonal
import Definitions.hex_91.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierMonomialMemRadicalExtendedMaximalIdealStatement
import Definitions.hex_f7.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierTermSystemIndexZeroCoefficientApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.UnitZero

theorem GlobalTheory.Poinc.Sep.UnitZero.qW_nsmul {s : ℕ} (W : Matrix (Fin s) (Fin s) ℤ) {X : Type} [AddCommGroup X] (β : LinearMap.BilinForm ℤ X)
    (N : ℕ) (ν : Fin s → X) : qW W β (fun u => N • ν u) = (N : ℤ) ^ 2 * qW W β ν := by sorry
