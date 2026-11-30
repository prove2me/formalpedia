-- Prove2me | Theorems.hex_b2.hex_02.Thm_GlobalTheory_PsType_BlockTheta_emb_rl
-- name    : GlobalTheory.PsType.BlockTheta.emb_rl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:29:35.041833+00:00
-- url     : https://prove2.me/theorems/b2026a48-9842-4a6e-9231-730579149088
-- title:
--   Block Theta: emb rl
-- statement:
--   The Block Theta construction uses the emb rl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeCharacterBlockDiagonal.lean#L92-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeCharacterBlockDiagonal.lean#L92-L95

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_de.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingPrincipalMinorMulModConductorStatement
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterBlockDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType Matrix
noncomputable section
open GlobalTheory GlobalTheory.PsType GlobalTheory.PsType.BlockTheta
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r t : ℕ}

theorem GlobalTheory.PsType.BlockTheta.emb_rl (a : GL (Fin r) k) (b : GL (Fin t) k) (i : Fin t) (j : Fin r) :
    (emb₂ k (stdSum (rfl : r + t = r + t)) (a, b)).val (Fin.natAdd r i) (Fin.castAdd t j) = 0 := by sorry
