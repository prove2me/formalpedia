-- Prove2me | Theorems.hex_ce.hex_81.Thm_GlobalTheory_OrthFilt_termW_eq_val
-- name    : GlobalTheory.OrthFilt.termW_eq_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:59:12.374283+00:00
-- url     : https://prove2.me/theorems/ce81925e-9041-5d2d-bedb-48dd1b987e29
-- title:
--   Orth Filt: term W eq val
-- statement:
--   The Orth Filt construction uses the term W eq val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanTermFormula.lean#L223-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanTermFormula.lean#L223-L290

import Mathlib
import Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedRankOne
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_83.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnRegularFlagged
import Definitions.hex_45.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticVarietyBundleMapSetup
import Definitions.hex_31.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyArithDimensionStatement
import Definitions.hex_65.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyValueUniqueStatement
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDescendsSameValueStatement
import Definitions.hex_92.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualFlagValuePreservedStatement
import Definitions.hex_33.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDualMetricIsometricStatement
import Definitions.hex_fd.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagValuePullbackCoverStatement
import Definitions.hex_02.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernPushForwardStatement
import Definitions.hex_e8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernHeightStatement
import Definitions.hex_05.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernCoverChainStatement
import Definitions.hex_79.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricPullbackStatement
import Definitions.hex_4a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricFlagIsometryStatement
import Definitions.hex_69.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalEmbeddingAdaptedFlagStatement
import Definitions.hex_e5.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericMapToModuliBaseStatement
import Definitions.hex_c6.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenMetricComparisonNormalBaseStatement
import Definitions.hex_b6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenMetricIsometryNormalBaseStatement
import Definitions.hex_17.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionLineAdelesStatement
import Definitions.hex_95.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTermFormula
import Theorems.hex_b9.hex_3a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CovariantSecondFundamentalForm_SameJet_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.MixDens GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Published
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OrthFilt
open GlobalTheory.FlagFibre (Low)

theorem GlobalTheory.OrthFilt.termW_eq_val : GlobalTheory.CovTop.HypothesesXH → Hypotheses2 → HypothesesH → RegularAlteration → OnObj fun D O _ _ _ _ =>
    ∀ c (M : DRBase O c) (R : ℝ), 2 ≤ R → termW O c R =
      M.val R (genericPoint M.B) (dimGr D.what₂.Tau O.N O.j - 1) / (Module.finrank ℚ D.what₂.LL : ℝ) := by sorry
