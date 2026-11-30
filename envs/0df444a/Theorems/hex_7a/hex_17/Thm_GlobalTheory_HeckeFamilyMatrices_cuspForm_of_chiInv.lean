-- Prove2me | Theorems.hex_7a.hex_17.Thm_GlobalTheory_HeckeFamilyMatrices_cuspForm_of_chiInv
-- name    : GlobalTheory.HeckeFamilyMatrices.cuspForm_of_chiInv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:08:43.447647+00:00
-- url     : https://prove2.me/theorems/7a17310e-0fce-51e1-bde1-7827b59906bd
-- title:
--   Hecke Family Matrices: cusp Form of chi Inv
-- statement:
--   The Hecke Family Matrices construction uses the cusp Form of chi Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCuspFormGammaOneOfNebentypusCuspidal.lean#L7-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCuspFormGammaOneOfNebentypusCuspidal.lean#L7-L20

import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_6c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCuspFormGammaOneOfNebentypusCuspidal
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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices

theorem GlobalTheory.HeckeFamilyMatrices.cuspForm_of_chiInv : ∀ (N : ℕ) (k : ℤ) (χ : DirichletCharacter ℂ N) (G : ℍ → ℂ), 0 < N →
    CuspAll k G → ChiInv k N N χ G → ∃ f : CuspForm (Gamma1 N) k, ⇑f = G := by sorry
