-- Prove2me | Theorems.hex_a8.hex_e6.Thm_P2M_GlobalTheory_SqStepK_PiLocalization__quadratic_tower_step_base_stage_f0d23bb6d7c5
-- name    : P2M_GlobalTheory_SqStepK_PiLocalization__quadratic_tower_step_base_stage_f0d23bb6d7c5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:58:04.737797+00:00
-- url     : https://prove2.me/theorems/a8e6bfb5-f613-5e12-ab16-f91ad12bd3af
-- title:
--   P2 M Global Theory Sq Step K Pi Localization  quadratic tower step base stage f0d23bb6d7c5: P2 M Global Theory Sq Step K Pi Localization  quadratic tower step base stage f0d23bb6d7c5
-- statement:
--   The P2 M Global Theory Sq Step K Pi Localization  quadratic tower step base stage f0d23bb6d7c5 construction uses the P2 M Global Theory Sq Step K Pi Localization  quadratic tower step base stage f0d23bb6d7c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/QuadraticTowerStepStageInduction.lean#L19-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/QuadraticTowerStepStageInduction.lean#L19-L44

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_b3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerStageExtensionExists
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_29.hex_f4.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ExistsSmallTripleOfWeilVacuum
import Definitions.hex_ea.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerStageExtensionExistsStatement
import Definitions.hex_ad.hex_a0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_QuadraticTowerStepStageInduction
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SqStepK GlobalTheory.SqStepK.PiLocalization₂

theorem P2M_GlobalTheory_SqStepK_PiLocalization__quadratic_tower_step_base_stage_f0d23bb6d7c5 : _root_.GlobalTheory.FunPr.ThetaLocalInputs → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.ThetaIntegralsAgree → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.LocalMatching →
  GBig fun {D} T _ _ G μ₀ _ _ _ => ∀ (W : G.Weil) (S : GridChoice W Set.univ), IsStdChar D W.ψ (-1) →
    NumbersIn D.what₂.embLL S μ₀ → ∀ (i j : Fin D.R.m) (p q : ℕ) (A A' WW : HSp D) (X : Tri T A A' WW),
      GlobalTheory.SqTower.IsStageC W i j p (q + 1) X → ∃ (B' WW₁ : HSp D) (Y : Tri T A B' WW₁),
        GlobalTheory.SqTower.IsStageC W i j p q Y ∧ GlobalTheory.SqStepK.IsStepB X Y := by sorry

alias «GlobalTheory».«SqStepK».«PiLocalization₂».«quadratic_tower_step_base_stage» := P2M_GlobalTheory_SqStepK_PiLocalization__quadratic_tower_step_base_stage_f0d23bb6d7c5
