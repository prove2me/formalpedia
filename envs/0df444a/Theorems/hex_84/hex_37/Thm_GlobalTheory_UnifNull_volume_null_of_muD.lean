-- Prove2me | Theorems.hex_84.hex_37.Thm_GlobalTheory_UnifNull_volume_null_of_muD
-- name    : GlobalTheory.UnifNull.volume_null_of_muD
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:05:21.694513+00:00
-- url     : https://prove2.me/theorems/8437cc2e-aa82-5af0-9413-7d17bf2c0351
-- title:
--   Unif Null: volume null of mu D
-- statement:
--   The Unif Null construction uses the volume null of mu D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UniformisationNullSetsToPointClassNull.lean#L78-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UniformisationNullSetsToPointClassNull.lean#L78-L102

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

theorem GlobalTheory.UnifNull.volume_null_of_muD {ι : Type} [Fintype ι] {p q : ℕ} {N : Set (ι × Fin p × Fin q → ℂ)}
    (hN : N ⊆ DomFlat ι p q) (h0 : muD ι p q N = 0) : volume N = 0 := by sorry
