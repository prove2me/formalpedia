-- Prove2me | Theorems.hex_90.hex_8a.Thm_GlobalTheory_KZ_H3_LamInj_gamma_le_of_dvd
-- name    : GlobalTheory.KZ.H3.LamInj.gamma_le_of_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:55:45.152022+00:00
-- url     : https://prove2.me/theorems/908a6afe-621f-5ed5-8984-64de1588300d
-- title:
--   Lam Inj: gamma le of dvd
-- statement:
--   The Lam Inj construction uses the gamma le of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerRelatedPairFstEqZeroOfTrivial.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerRelatedPairFstEqZeroOfTrivial.lean#L25-L34

import Mathlib
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_c3.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TrivialEigenvalueCongruenceVanishesStatement
import Definitions.hex_6e.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerRelatedPairFstEqZeroOfTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3 GlobalTheory.KZ.H3.LamInj

theorem GlobalTheory.KZ.H3.LamInj.gamma_le_of_dvd {N M : ℕ} (h : N ∣ M) : CongruenceSubgroup.Gamma M ≤ CongruenceSubgroup.Gamma N := by sorry
