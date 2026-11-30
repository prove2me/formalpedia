-- Prove2me | Theorems.hex_d0.hex_23.Thm_GlobalTheory_CompanionTheory_BZPhiPG_HpgEmb_glEmbMat_cc
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.HpgEmb.glEmbMat_cc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:33:39.22503+00:00
-- url     : https://prove2.me/theorems/d023a359-7bcd-5d26-a347-0f0579061d17
-- title:
--   Hpg Emb: gl Emb Mat cc
-- statement:
--   The Hpg Emb construction uses the gl Emb Mat cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicProjShiftedEmbedding.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicProjShiftedEmbedding.lean#L40-L44

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_8a.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicProjShiftedEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.HpgEmb
variable (k : Type) [Field k]

theorem GlobalTheory.CompanionTheory.BZPhiPG.HpgEmb.glEmbMat_cc (n : ℕ) (A : Matrix (Fin n) (Fin n) k) (a b : Fin n) :
    glEmbMat k n A (Fin.castSucc a) (Fin.castSucc b) = A a b := by sorry
