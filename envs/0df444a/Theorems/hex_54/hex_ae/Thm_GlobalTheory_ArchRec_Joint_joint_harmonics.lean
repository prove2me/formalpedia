-- Prove2me | Theorems.hex_54.hex_ae.Thm_GlobalTheory_ArchRec_Joint_joint_harmonics
-- name    : GlobalTheory.ArchRec.Joint.joint_harmonics
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:10:41.042646+00:00
-- url     : https://prove2.me/theorems/54aefb8f-33f6-5999-b60a-85692cc2f538
-- title:
--   Joint: joint harmonics
-- statement:
--   The Joint construction uses the joint harmonics property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockModelJointHarmonicsFormNormalisationUniquene.lean#L143-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockModelJointHarmonicsFormNormalisationUniquene.lean#L143-L162

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsSubOfDisjoint
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Definitions.hex_ef.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockModelJointHarmonicsFormNormalisationUniquene
import Theorems.hex_73.hex_ec.Thm_GlobalTheory_JointHarm_joint_harmonics

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH MvPolynomial Matrix
open GlobalTheory.ArchRec GlobalTheory.FockDeg GlobalTheory.FockAlg.HarmStable
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.Joint
variable {p q r s : ℕ}

theorem GlobalTheory.ArchRec.Joint.joint_harmonics : ∀ (X : ProvA) (p q r s : ℕ) (μ : Ix p q → ℚ) (μ' : Ix r s → ℚ),
    (∀ Φ, CJoint (fockAct1 p q r s) (fockAct2 p q r s) μ μ' Φ ↔
      Φ ∈ (X.fock p q r s).J ∧ IsHW (fockAct1 p q r s) μ Φ ∧ IsHW (fockAct2 p q r s) μ' Φ) ∧
    (∀ Φ, CJoint (fockAct1 p q r s) (fockAct2 p q r s) μ μ' Φ →
      ∃ c : ℝ, 0 < c ∧ JointHW (X.fock p q r s) μ μ' ((c : ℂ) • Φ)) ∧
    ∀ Φ Φ', CJoint (fockAct1 p q r s) (fockAct2 p q r s) μ μ' Φ →
      CJoint (fockAct1 p q r s) (fockAct2 p q r s) μ μ' Φ' → ∃ c : ℂ, Φ' = c • Φ := by sorry
