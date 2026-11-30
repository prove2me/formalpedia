-- Prove2me | Theorems.hex_93.hex_7c.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_exists_lift
-- name    : GlobalTheory.CompanionTheory.Jp.Hgt.exists_lift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:53:19.200986+00:00
-- url     : https://prove2.me/theorems/937c5669-bd64-549f-b2e6-4475c813ee3b
-- title:
--   Hgt: exists lift
-- statement:
--   The Hgt construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L110-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L110-L115

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_b0.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Hgt
variable {n : ℕ}
variable {O : Type} [CommRing O] [IsLocalRing O]

theorem GlobalTheory.CompanionTheory.Jp.Hgt.exists_lift {ι : Type} [Fintype ι] [DecidableEq ι] (G : GL ι (IsLocalRing.ResidueField O)) :
    ∃ P : GL ι O, P.1.map (IsLocalRing.residue O) = G.1 := by sorry
