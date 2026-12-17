-- Prove2me | Theorems.hex_68.hex_47.Thm_GlobalTheory_UnifSlice_continuous_unflat
-- name    : GlobalTheory.UnifSlice.continuous_unflat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:18:50.754793+00:00
-- url     : https://prove2.me/theorems/68471fca-01c8-5a61-b289-c9da58fd7604
-- title:
--   Unif Slice: continuous unflat
-- statement:
--   The Unif Slice construction uses the continuous unflat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicFrameSliceComponentUniformisati.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicFrameSliceComponentUniformisati.lean#L44-L46

import Mathlib
import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_8c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegSqZero
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtEqOfPtOfFrameEq
import Definitions.hex_f9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameDomainCoordinatesHolomorphic
import Definitions.hex_52.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtOfFrameEqOfPointEq
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
import Definitions.hex_2e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedDomainArithmeticGroupLocallyInjectiveStatement
import Definitions.hex_ef.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFrameSliceComponentUniformisati
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open scoped ComplexOrder Topology
open ReciprocityTheory.L2DbarEstimates (V)
open ReciprocityTheory.ChartRestriction.G.FD (Frame mat)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnifSlice
open Matrix Formalism.DegreeFormula GlobalTheory.TrueCx ReciprocityTheory.ChartRestriction.G.FD

theorem GlobalTheory.UnifSlice.continuous_unflat {ι : Type} {p q : ℕ} :
    Continuous (unflat : (ι × Fin p × Fin q → ℂ) → ι → Matrix (Fin p) (Fin q) ℂ) := by sorry
