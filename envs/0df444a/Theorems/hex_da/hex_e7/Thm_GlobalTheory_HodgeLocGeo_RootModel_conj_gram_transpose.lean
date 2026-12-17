-- Prove2me | Theorems.hex_da.hex_e7.Thm_GlobalTheory_HodgeLocGeo_RootModel_conj_gram_transpose
-- name    : GlobalTheory.HodgeLocGeo.RootModel.conj_gram_transpose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:13:51.132908+00:00
-- url     : https://prove2.me/theorems/dae7ebe8-2331-5ae3-aae5-05931483bafe
-- title:
--   Root Model: conj gram transpose
-- statement:
--   The Root Model construction uses the conj gram transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericUnitEquationChart.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericUnitEquationChart.lean#L30-L35

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_c9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartExponentialToroidalModel
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_fb.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricGramHolomorphicFrameForm
import Definitions.hex_27.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DivisorDecompositionFlagSteps
import Definitions.hex_d7.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicChartAffineNeighbourhoodStatement
import Definitions.hex_a7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFrameChartOffBoundaryStatement
import Definitions.hex_2b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFrameChartOffBoundarySecond
import Definitions.hex_93.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericUnitEquationChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.AnForm.M GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam
open Filter Topology
open Matrix
open scoped ComplexOrder
open GlobalTheory.HodgeLocGeo
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Mean4O GlobalTheory.Mean4 ReciprocityTheory.AnForm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory GlobalTheory.CxPts
open GlobalTheory GlobalTheory.HodgeLocGeo GlobalTheory.HodgeLocGeo.RootModel

theorem GlobalTheory.HodgeLocGeo.RootModel.conj_gram_transpose {m n : ℕ} (c : ℝ) (B : Matrix (Fin m) (Fin m) ℂ) (Gm : Matrix (Fin m) (Fin n) ℂ)
    (P : Matrix (Fin n) (Fin n) ℂ) (Gr : Matrix (Fin m) (Fin m) ℂ) (h : Grᵀ = (c : ℂ) • (Gm * P * Gmᴴ)) :
    (Bᴴ * Gr * B)ᵀ = (c : ℂ) • ((Bᵀ * Gm) * P * (Bᵀ * Gm)ᴴ) := by sorry
