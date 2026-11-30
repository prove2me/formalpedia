-- Prove2me | Theorems.hex_6f.hex_4c.Thm_GlobalTheory_KZ_H3_LamInj_gamma_le_gam
-- name    : GlobalTheory.KZ.H3.LamInj.gamma_le_gam
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:57:12.226155+00:00
-- url     : https://prove2.me/theorems/6f4ccbc7-1f82-4b49-90dd-c99c56d0afeb
-- title:
--   Lam Inj: gamma le gam
-- statement:
--   The Lam Inj construction uses the gamma le gam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerRelatedPairFstEqZeroOfTrivial.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerRelatedPairFstEqZeroOfTrivial.lean#L36-L40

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

theorem GlobalTheory.KZ.H3.LamInj.gamma_le_gam (N l : ℕ) : CongruenceSubgroup.Gamma (N * l) ≤ Gam N l := by sorry
