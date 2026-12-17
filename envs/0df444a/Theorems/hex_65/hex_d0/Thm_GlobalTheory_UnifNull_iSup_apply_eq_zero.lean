-- Prove2me | Theorems.hex_65.hex_d0.Thm_GlobalTheory_UnifNull_iSup_apply_eq_zero
-- name    : GlobalTheory.UnifNull.iSup_apply_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:15:13.808154+00:00
-- url     : https://prove2.me/theorems/65d0c220-1456-5372-8d66-96d1403b192f
-- title:
--   Unif Null: i Sup apply eq zero
-- statement:
--   The Unif Null construction uses the i Sup apply eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UniformisationNullSetsToPointClassNull.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UniformisationNullSetsToPointClassNull.lean#L19-L26

import Mathlib
import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_95.hex_28.Def_Formalism_DegreeFormula_Statement
import Definitions.hex_a5.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagComponentDimAndBaseDim
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
import Definitions.hex_70.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformisationComponentHolomorphicBoundedDomainStatement
import Definitions.hex_8f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformisationNullSetsToPointClassNull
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
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.UnifNull
open Set

theorem GlobalTheory.UnifNull.iSup_apply_eq_zero {Z : Type*} [MeasurableSpace Z] {ι : Type*} (μ : ι → Measure Z) {T : Set Z}
    (hT : MeasurableSet T) (h : ∀ i, μ i T = 0) : (⨆ i, μ i) T = 0 := by sorry
