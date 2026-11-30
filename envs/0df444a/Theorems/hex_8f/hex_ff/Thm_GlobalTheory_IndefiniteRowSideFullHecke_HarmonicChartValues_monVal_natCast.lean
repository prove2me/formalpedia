-- Prove2me | Theorems.hex_8f.hex_ff.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicChartValues_monVal_natCast
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.HarmonicChartValues.monVal_natCast
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:14:07.6751+00:00
-- url     : https://prove2.me/theorems/8fff97c0-d735-47f4-a442-75a81303b907
-- title:
--   Harmonic Chart Values: mon Val nat Cast
-- statement:
--   The Harmonic Chart Values construction uses the mon Val nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/HarmonicChartValues.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/HarmonicChartValues.lean#L24-L29

import Mathlib
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_PrimitiveGermFrames
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_da.hex_d2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HarmonicChartValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HarmonicChartValues
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws GlobalTheory.IndefiniteRowSideFullHecke.PrimitiveGermFrames
variable {S : Type} [CommRing S] [Algebra ℚ S] {d : ℕ} {O : Type} [CommRing O] [StarRing O]

theorem GlobalTheory.IndefiniteRowSideFullHecke.HarmonicChartValues.monVal_natCast (B : Germ.FB S d O) (h : Germ.PS S 2 d) (w0 : O) (m : ℕ) (f : Germ.PS S 1 d)
    {κ : Type} [Fintype κ] (u : κ → Fin d → S) (α : κ →₀ ℕ) :
    monVal B h w0 (m : ℤ) f u α = B.nabVal S h w0 m f u (MvPolynomial.monomial α 1) := by sorry
