-- Prove2me | Theorems.hex_cd.hex_1a.Thm_GlobalTheory_CompanionTheory_Lbc_c3
-- name    : GlobalTheory.CompanionTheory.Lbc.c3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:19:05.04337+00:00
-- url     : https://prove2.me/theorems/cd1a4071-d627-42ad-9c54-56b151a041a3
-- title:
--   Lbc: c3
-- statement:
--   The Lbc construction uses the c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImportsBisTer.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImportsBisTer.lean#L11-L15

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_94.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetFixedVectorLiftStatement
import Definitions.hex_9b.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetProjectionFixedSurjectiveStatement
import Definitions.hex_89.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrictlyDominantHeckeKernelStatement
import Definitions.hex_63.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsBisTer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Lbc

theorem GlobalTheory.CompanionTheory.Lbc.c3 : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], PositivityTheory.Lbc.C3 k := by sorry
