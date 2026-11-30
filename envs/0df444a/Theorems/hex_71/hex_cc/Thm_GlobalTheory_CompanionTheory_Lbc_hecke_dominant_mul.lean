-- Prove2me | Theorems.hex_71.hex_cc.Thm_GlobalTheory_CompanionTheory_Lbc_hecke_dominant_mul
-- name    : GlobalTheory.CompanionTheory.Lbc.hecke_dominant_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:53:21.084261+00:00
-- url     : https://prove2.me/theorems/71ccc07b-88e4-53ad-b4b4-0141b43347ee
-- title:
--   Lbc: hecke dominant mul
-- statement:
--   The Lbc construction uses the hecke dominant mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetFixedFirstCondition.lean#L10-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetFixedFirstCondition.lean#L10-L32

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_e3.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantIwahoriCosetRepsStatement
import Definitions.hex_fd.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorCosetSumStatement
import Definitions.hex_76.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetFixedFirstCondition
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

theorem GlobalTheory.CompanionTheory.Lbc.hecke_dominant_mul : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k], PositivityTheory.Lbc.C1 k := by sorry
