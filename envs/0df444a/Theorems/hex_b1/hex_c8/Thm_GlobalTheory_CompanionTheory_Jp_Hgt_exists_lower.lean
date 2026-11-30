-- Prove2me | Theorems.hex_b1.hex_c8.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_exists_lower
-- name    : GlobalTheory.CompanionTheory.Jp.Hgt.exists_lower
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:56:16.48893+00:00
-- url     : https://prove2.me/theorems/b1c8d2dc-d764-443e-aede-e962226f3d07
-- title:
--   Hgt: exists lower
-- statement:
--   The Hgt construction uses the exists lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L117-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L117-L131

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

theorem GlobalTheory.CompanionTheory.Jp.Hgt.exists_lower (M : Matrix (Fin n) (Ix n) O)
    (hM : LinearIndependent (IsLocalRing.ResidueField O) (fun j c => IsLocalRing.residue O (M j c))) :
    ∃ κ : GL (Ix n) O, ∀ j c, κ.1 (Sum.inr j) c = M j c := by sorry
