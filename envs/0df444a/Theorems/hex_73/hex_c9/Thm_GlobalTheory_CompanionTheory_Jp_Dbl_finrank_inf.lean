-- Prove2me | Theorems.hex_73.hex_c9.Thm_GlobalTheory_CompanionTheory_Jp_Dbl_finrank_inf
-- name    : GlobalTheory.CompanionTheory.Jp.Dbl.finrank_inf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:53:21.249648+00:00
-- url     : https://prove2.me/theorems/73c97f27-5be1-5d37-82ce-fed05c53dbf2
-- title:
--   Dbl: finrank inf
-- statement:
--   The Dbl construction uses the finrank inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicDoubleCosetOfEqualCorank.lean#L142-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicDoubleCosetOfEqualCorank.lean#L142-L162

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_73.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicDoubleCosetOfEqualCorank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp Module
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Dbl
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k V]
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.Jp.Dbl.finrank_inf (g : GL (Ix n) k) :
    finrank k ↥(sS (k := k) (n := n) ⊓ LinearMap.range (phi g)) + (dBlk g).rank = n := by sorry
