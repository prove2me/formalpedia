-- Prove2me | Theorems.hex_c7.hex_51.Thm_GlobalTheory_Core_Rk_Seesaw_weight_data
-- name    : GlobalTheory.Core.Rk.Seesaw.weight_data
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:35:55.046424+00:00
-- url     : https://prove2.me/theorems/c7514494-cc43-591e-ae63-66e5980c5f28
-- title:
--   Seesaw: weight data
-- statement:
--   The Seesaw construction uses the weight data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeesawFubiniTwoLiftsModerateGrowthKernels.lean#L86-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeesawFubiniTwoLiftsModerateGrowthKernels.lean#L86-L104

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_74.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsGrowthSobNeTopOfIsAutFunSm
import Definitions.hex_e8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegrableUnitaryQuotientHeightPowMulRapidlyDecrStatement
import Definitions.hex_cd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralKernelLiftsFubiniSigmaFiniteStatement
import Definitions.hex_94.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeesawFubiniTwoLiftsModerateGrowthKernels
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.Seesaw
variable {D : D7}

theorem GlobalTheory.Core.Rk.Seesaw.weight_data {A : HSp D} (m : Measure (GA D A)) (hm : m.IsHaarMeasure) {u : GA D A → ℂ}
    (hu : GlobalTheory.Grow.RapidDec A u) {c : ℝ} (hc : 0 ≤ c) (a : ℕ) :
    (∀ q : AutQ A, ENNReal.ofReal (c * GlobalTheory.Grow.quotHeight A q.out ^ a) ≤
      ENNReal.ofReal (1 + c * GlobalTheory.Grow.quotHeight A q.out ^ a) ^ 2) ∧
    ∫⁻ q, ENNReal.ofReal (1 + c * GlobalTheory.Grow.quotHeight A q.out ^ a) * ‖u q.out‖ₑ ∂autMeasure A m ≠ ⊤ := by sorry
