-- Prove2me | Theorems.hex_65.hex_a7.Thm_GlobalTheory_CompanionTheory_BZPhiPG_HpgEmb_glEmbMat_cl
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.HpgEmb.glEmbMat_cl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:33:47.474267+00:00
-- url     : https://prove2.me/theorems/65a7e70d-c8e7-5655-a625-9df95c872e04
-- title:
--   Hpg Emb: gl Emb Mat cl
-- statement:
--   The Hpg Emb construction uses the gl Emb Mat cl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicProjShiftedEmbedding.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicProjShiftedEmbedding.lean#L52-L56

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

theorem GlobalTheory.CompanionTheory.BZPhiPG.HpgEmb.glEmbMat_cl (n : ℕ) (A : Matrix (Fin n) (Fin n) k) (a : Fin n) :
    glEmbMat k n A (Fin.castSucc a) (Fin.last n) = 0 := by sorry
