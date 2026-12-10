-- Prove2me | Theorems.hex_53.hex_6d.Thm_GlobalTheory_Branching_detPow_detShift_eq
-- name    : GlobalTheory.Branching.detPow_detShift_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T11:01:17.386291+00:00
-- url     : https://prove2.me/theorems/536dea51-6da7-5da6-8d98-d9814ab2cf5f
-- title:
--   Branching: det Pow det Shift eq
-- statement:
--   The Branching construction uses the det Pow det Shift eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSurjectiveDetPowMulDualWeyl.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSurjectiveDetPowMulDualWeyl.lean#L30-L38

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenericDetPowMulHw
import Definitions.hex_41.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIrreducibleSmallRepUnitary
import Definitions.hex_60.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSurjectiveDetPowMulDualWeyl
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_97.hex_de.Thm_GlobalTheory_IsLogBounded_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions Formalism.CohomologicalDescent.DepthNonnegative GlobalTheory.ExpFrame GlobalTheory.FrameAut
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.Branching

theorem GlobalTheory.Branching.detPow_detShift_eq {n : ℕ} (ν : Fin n → ℕ) (c : ℤ) (lam : DomWeight n)
    (h : ∀ a, lam.w a = (ν a : ℤ) + c) (g : GL (Fin n) ℂ) :
    detPow ℂ n g lam.detShift = detPow ℂ n g c * (g : Matrix (Fin n) (Fin n) ℂ).det ^ lastNat ν := by sorry
