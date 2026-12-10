-- Prove2me | Theorems.hex_58.hex_9a.Thm_P2M_GlobalTheory_SqStepK_PiLocalization__stage_first_a8b14b66d988
-- name    : P2M_GlobalTheory_SqStepK_PiLocalization__stage_first_a8b14b66d988
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T09:23:21.721142+00:00
-- url     : https://prove2.me/theorems/589aed32-8860-551d-8e7a-842b7874af5b
-- title:
--   P2 M Global Theory Sq Step K Pi Localization  stage first a8b14b66d988: P2 M Global Theory Sq Step K Pi Localization  stage first a8b14b66d988
-- statement:
--   The P2 M Global Theory Sq Step K Pi Localization  stage first a8b14b66d988 construction uses the P2 M Global Theory Sq Step K Pi Localization  stage first a8b14b66d988 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TowerStageExtensionExists.lean#L28-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TowerStageExtensionExists.lean#L28-L53

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_f7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFits
import Definitions.hex_3d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneSplit
import Definitions.hex_1d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualLatticeHasRigidification
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneSplitSelfDualHermitianComplementStatement
import Definitions.hex_18.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedFamilyTripleExists
import Definitions.hex_b3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerStageExtensionExists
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

theorem P2M_GlobalTheory_SqStepK_PiLocalization__stage_first_a8b14b66d988 : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.ThetaIntegralsAgree → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.LocalMatching →
  GBig fun {D} T _ _ G μ₀ _ _ _ => ∀ (W : G.Weil) (S : GridChoice W Set.univ), IsStdChar D W.ψ (-1) →
    NumbersIn D.what₂.embLL S μ₀ → ∀ (i j : Fin D.R.m) (p q : ℕ) (A A' WW : HSp D) (X : Tri T A A' WW),
      GlobalTheory.SqTower.IsStageC W i j p (q + 1) X → ∃ (B' WW₁ : HSp D) (Y : Tri T A B' WW₁),
        GlobalTheory.SqTower.IsStageC W i j p q Y ∧ GlobalTheory.SqStepK.IsStepB X Y := by sorry

alias «GlobalTheory».«SqStepK».«PiLocalization₂».«stage_first» := P2M_GlobalTheory_SqStepK_PiLocalization__stage_first_a8b14b66d988
