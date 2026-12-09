-- Prove2me | Theorems.hex_87.hex_27.Thm_GlobalTheory_FlagFibre_densF_eq
-- name    : GlobalTheory.FlagFibre.densF_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T00:13:42.514345+00:00
-- url     : https://prove2.me/theorems/8727ce5e-ca93-5990-9bec-e26f752aea48
-- title:
--   Flag Fibre: dens F eq
-- statement:
--   The Flag Fibre construction uses the dens F eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MeasurePreservingCurry.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MeasurePreservingCurry.lean#L57-L60

import Mathlib
import Definitions.hex_c4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBlockOrderedSumEquivTrueIndex
import Definitions.hex_4f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingGlueLowerUnitriangularBlocksStatement
import Definitions.hex_3c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LintegralFlagDensityFibreBoundedDomainStatement
import Definitions.hex_76.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeadingMinorSignsOverBoundedFlagDomainStatement
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LintegralPiFibreMeasurePreservingStatement
import Definitions.hex_67.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingFlagFibreChartCoordinatesStatement
import Definitions.hex_34.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DomainPointStabilizerTrivialStatement
import Definitions.hex_95.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFundamentalSetChartPreimageFundamentalDomainStatement
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingCurry
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.HodgeDomain GlobalTheory.TrueCx GlobalTheory.FlagFibre
open scoped ComplexOrder ENNReal
noncomputable section
open GlobalTheory GlobalTheory.FlagFibre
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r j : ℕ} (X : Data E r) (hj : j ≤ r) {Tau : Type}
  [Fintype Tau] (κ : Tau ≃ X.Ψ)

theorem GlobalTheory.FlagFibre.densF_eq (z : V (nd X)) :
    densF X (x0F X) z = ∏ t, dens (sgnMat r X.p0) (coords X κ z t) := by sorry
