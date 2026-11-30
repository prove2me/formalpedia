-- Prove2me | Theorems.hex_d0.hex_4f.Thm_P2M_GlobalTheory_CompanionTheory_MirLevi_mirChar_uv__47c1a91a2ec3
-- name    : P2M_GlobalTheory_CompanionTheory_MirLevi_mirChar_uv__47c1a91a2ec3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:38:58.378082+00:00
-- url     : https://prove2.me/theorems/d04f3862-1729-5519-964e-cc3e55190488
-- title:
--   P2 M Global Theory Companion Theory Mir Levi mir Char uv  47c1a91a2ec3: P2 M Global Theory Companion Theory Mir Levi mir Char uv  47c1a91a2ec3
-- statement:
--   The P2 M Global Theory Companion Theory Mir Levi mir Char uv  47c1a91a2ec3 construction uses the P2 M Global Theory Companion Theory Mir Levi mir Char uv  47c1a91a2ec3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiPgRankZeroHolds.lean#L213-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiPgRankZeroHolds.lean#L213-L215

import Mathlib
import Definitions.hex_3a.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MvecLeviMulUv
import Definitions.hex_d0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMemTwKerPolyBall
import Definitions.hex_4a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFourierExpansion
import Definitions.hex_bf.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjContinuous
import Definitions.hex_29.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInducedBallIndicatorStatement
import Definitions.hex_f7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantFiniteBallSumStatement
import Definitions.hex_e7.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionBallIndicatorSpanStatement
import Definitions.hex_11.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_PhiPG0
import Definitions.hex_a3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgRankZeroHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirLevi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]

theorem P2M_GlobalTheory_CompanionTheory_MirLevi_mirChar_uv__47c1a91a2ec3 (ψ : AddChar k Circle) (N : ℕ) (x : Fin (N + 1) → k) :
    ((mirChar k ψ N ⟨uv (N + 1) x, uv_mem _ x⟩ : ℂˣ) : ℂ) = ((ψ (x (Fin.last N)) : Circle) : ℂ) := by sorry

alias «GlobalTheory».«CompanionTheory».«MirLevi».«mirChar_uv'» := P2M_GlobalTheory_CompanionTheory_MirLevi_mirChar_uv__47c1a91a2ec3
