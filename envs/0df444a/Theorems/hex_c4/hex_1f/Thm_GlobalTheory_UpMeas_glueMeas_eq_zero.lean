-- Prove2me | Theorems.hex_c4.hex_1f.Thm_GlobalTheory_UpMeas_glueMeas_eq_zero
-- name    : GlobalTheory.UpMeas.glueMeas_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:16:15.639121+00:00
-- url     : https://prove2.me/theorems/c41f9a24-1c50-58bc-b3f3-156d783ca09f
-- title:
--   Up Meas: glue Meas eq zero
-- statement:
--   The Up Meas construction uses the glue Meas eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryIntegralOffStrata.lean#L255-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryIntegralOffStrata.lean#L255-L278

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_7a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetInterPreimage
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubsetPartitionNull
import Definitions.hex_ef.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedImmersionChartInjectiveDerivative
import Definitions.hex_5c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordsBaseChange
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_67.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryIntegralOffStrata
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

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
open GlobalTheory GlobalTheory.UpMeas
open CategoryTheory AlgebraicGeometry Limits Set Filter Topology NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.ArchLim GlobalTheory.FinChart GlobalTheory.ChartGlue
open ReciprocityTheory.L2DbarEstimates (V cHess)
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Hor
open scoped ENNReal

theorem GlobalTheory.UpMeas.glueMeas_eq_zero {n : ℕ} {M ι : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    (e : ι → OpenPartialHomeomorph M (V n)) (ρ : ι → M → ℝ≥0∞) {F : Set M} (hF : MeasurableSet F)
    (h0 : ∀ i, ∀ y ∈ (e i).source ∩ F, ρ i y = 0) : glueMeas e ρ F = 0 := by sorry
