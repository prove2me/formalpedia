-- Prove2me | Theorems.hex_cd.hex_11.Thm_GlobalTheory_Core_Rk_IP_Model_heckeForm_hypotheses
-- name    : GlobalTheory.Core.Rk.IP.Model.heckeForm_hypotheses
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:37:21.203925+00:00
-- url     : https://prove2.me/theorems/cd1105b7-5bd1-5517-9128-07e98c6198da
-- title:
--   Model: hecke Form hypotheses
-- statement:
--   The Model construction uses the hecke Form hypotheses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsIsParamFunOne.lean#L247-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsIsParamFunOne.lean#L247-L278

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Definitions.hex_43.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTilde
import Definitions.hex_4d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsEtaTildeUnramified
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_aa.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfTwoMem
import Definitions.hex_79.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSatakeParamTrivialBoundUnitaryGL
import Definitions.hex_eb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilDatumAtPlaceEqLatticeIntertwinerMulDetChar
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_e2.hex_68.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IntegrableOfIsAniso
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsParamFunOne
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.IP.Model
open scoped ComplexConjugate Matrix NNReal ComplexOrder
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.Core.Rk.IP.Model.heckeForm_hypotheses (D : D7) {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    ∃ (A B : HSp D) (ψ : _) (θ : _) (χA χB : _) (sA : _) (sB : _) (cA : _) (a : _) (om : _) (ν : _) (𝓕 : _) (Φ : _)
      (m : Measure (GA D A)) (par : _), A.rank = n ∧
      Pair ψ θ A B χA χB sA sB t cA a om ν 𝓕 ∧ wittIndex B = 0 ∧ IsFockVec ψ θ A B sA sB Φ ∧ wcoef om ν 𝓕 Φ Φ 1 = 1 ∧
      Unram ψ A B χB (frameLat A) (frameLat B) ∅ Φ Φ ∧ m.IsHaarMeasure ∧ (fun _ => (1 : ℂ)) ∈ A0 θ A cA ∧
      LFun.IsParamFun D.sp.cm.sig A.gram (frameLat A) ((∅ : Finset (FinPl D)) : Set (FinPl D)) (fun _ => (1 : ℂ)) par ∧
      SphFun A (frameLat A) ∅ (fun _ => 1) ∧
      ∀ s, IntegrableOn (integrand om m ν 𝓕 (frameLat A) a Φ Φ (fun _ => 1) (fun _ => 1) s) (openOff A (frameLat A) ∅) m := by sorry
