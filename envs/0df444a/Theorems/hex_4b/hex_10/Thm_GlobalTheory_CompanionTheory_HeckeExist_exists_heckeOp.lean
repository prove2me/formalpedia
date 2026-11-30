-- Prove2me | Theorems.hex_4b.hex_10.Thm_GlobalTheory_CompanionTheory_HeckeExist_exists_heckeOp
-- name    : GlobalTheory.CompanionTheory.HeckeExist.exists_heckeOp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:57:01.366902+00:00
-- url     : https://prove2.me/theorems/4b1050ed-30c3-5307-a4db-a13c50b041d0
-- title:
--   Hecke Exist: exists hecke Op
-- statement:
--   The Hecke Exist construction uses the exists hecke Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetHeckeConditionHolds.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetHeckeConditionHolds.lean#L9-L17

import Mathlib
import Definitions.hex_3e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactFixedVectorProjection
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_1b.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetHeckeConditionHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeExist

theorem GlobalTheory.CompanionTheory.HeckeExist.exists_heckeOp : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k], PositivityTheory.Lbc.CH k := by sorry
