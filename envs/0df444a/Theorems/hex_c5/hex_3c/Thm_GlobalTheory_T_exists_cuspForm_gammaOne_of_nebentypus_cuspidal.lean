-- Prove2me | Theorems.hex_c5.hex_3c.Thm_GlobalTheory_T_exists_cuspForm_gammaOne_of_nebentypus_cuspidal
-- name    : GlobalTheory.T.exists_cuspForm_gammaOne_of_nebentypus_cuspidal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:18:03.431513+00:00
-- url     : https://prove2.me/theorems/c53c1631-aa37-504b-9384-ec6787a063bc
-- title:
--   T: exists cusp Form gamma One of nebentypus cuspidal
-- statement:
--   The T construction uses the exists cusp Form gamma One of nebentypus cuspidal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCuspFormGammaOneOfNebentypusCuspidalStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCuspFormGammaOneOfNebentypusCuspidalStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCuspFormGammaOneOfNebentypusCuspidal
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCuspFormGammaOneOfNebentypusCuspidalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_cuspForm_gammaOne_of_nebentypus_cuspidal : ∀ (N : ℕ) (k : ℤ) (χ : DirichletCharacter ℂ N) (G : ℍ → ℂ), 0 < N → CuspAll k G → ChiInv k N N χ G → ∃ f : CuspForm (Gamma1 N) k, ⇑f = G := by sorry
