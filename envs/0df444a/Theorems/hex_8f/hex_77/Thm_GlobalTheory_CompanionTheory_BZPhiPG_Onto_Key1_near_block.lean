-- Prove2me | Theorems.hex_8f.hex_77.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Onto_Key1_near_block
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.Onto.Key1.near_block
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:37:11.475891+00:00
-- url     : https://prove2.me/theorems/8f77f627-cf77-57c5-bfb7-d515c5c29c49
-- title:
--   Key1: near block
-- statement:
--   The Key1 construction uses the near block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentCongruenceFactorization.lean#L164-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentCongruenceFactorization.lean#L164-L174

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_6f.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulMemBall
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_67.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCellStructureData
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_4d.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentCongruenceFactorization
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Onto GlobalTheory.CompanionTheory.BZPhiPG.Onto.Key1
open GlobalTheory.SplitWeil ValuativeRel

theorem GlobalTheory.CompanionTheory.BZPhiPG.Onto.Key1.near_block {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (s : kˣ) {n : ℕ} (g : Mir k n)
    (hg : NearOne s ((g : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k)) :
    NearOne s ((mirabolicProjection k n g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) := by sorry
