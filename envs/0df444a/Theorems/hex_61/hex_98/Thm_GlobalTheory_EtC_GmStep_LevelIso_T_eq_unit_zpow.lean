-- Prove2me | Theorems.hex_61.hex_98.Thm_GlobalTheory_EtC_GmStep_LevelIso_T_eq_unit_zpow
-- name    : GlobalTheory.EtC.GmStep.LevelIso.T_eq_unit_zpow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:35:51.946153+00:00
-- url     : https://prove2.me/theorems/6198b68f-6efd-50e4-86ab-b7778f70d63b
-- title:
--   Level Iso: T eq unit zpow
-- statement:
--   The Level Iso construction uses the T eq unit zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentCechNerveLevelSpecTensorPower.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentCechNerveLevelSpecTensorPower.lean#L12-L17

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_5f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsoWidePullbackYoneda
import Definitions.hex_c7.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PiTensorLiftCompSingle
import Definitions.hex_7c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentCechNerveLevelSpecTensorPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GmStep GlobalTheory.EtC.GmStep.LevelIso

theorem GlobalTheory.EtC.GmStep.LevelIso.T_eq_unit_zpow (B : Type) [CommRing B] (m : ℤ) :
    (LaurentPolynomial.T m : LaurentPolynomial B) =
      ((laurentVarUnit B ^ m : (LaurentPolynomial B)ˣ) : LaurentPolynomial B) := by sorry
