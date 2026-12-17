-- Prove2me | Theorems.hex_7a.hex_d3.Thm_GlobalTheory_UnifFrame_eventually_mem_frames
-- name    : GlobalTheory.UnifFrame.eventually_mem_frames
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:13:55.484413+00:00
-- url     : https://prove2.me/theorems/7ad380be-8a46-5555-a632-49fdb9c643b4
-- title:
--   Unif Frame: eventually mem frames
-- statement:
--   The Unif Frame construction uses the eventually mem frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EventuallyLieEigenspaceFrameAtUniformisation.lean#L28-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EventuallyLieEigenspaceFrameAtUniformisation.lean#L28-L45

import Mathlib
import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_95.hex_28.Def_Formalism_DegreeFormula_Statement
import Definitions.hex_ec.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingCompEquiv
import Definitions.hex_2c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopChernDensityInvariantHolomorphicFrameChange
import Definitions.hex_36.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformisationComponentEqOfSameModulusPoint
import Definitions.hex_d9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComponentUniformisationContinuousOnAnalyticAtCha
import Definitions.hex_52.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceComplexPointsOfProjVariety
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_aa.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyLieEigenspaceFrameAtUniformisation
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open MeasureTheory Formalism.DegreeFormula GlobalTheory.TrueCx
open scoped Matrix
open Filter Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnifFrame
variable {F : Type} [Field F] {X : Var F} {σ' : F →+* ℂ}

theorem GlobalTheory.UnifFrame.eventually_mem_frames {ι : Type} [Finite ι] {m : ι → ℕ} {S : Fr (ratOf X) m 0} {y : CxPts X.str σ'}
    {A : Mat m X.Fn} (hA : A ∈ S.S (under y)) : ∀ᶠ z in 𝓝 y, A ∈ S.S (under z) := by sorry
