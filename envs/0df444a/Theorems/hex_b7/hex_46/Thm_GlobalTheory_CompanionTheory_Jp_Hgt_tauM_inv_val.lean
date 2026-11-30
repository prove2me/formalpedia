-- Prove2me | Theorems.hex_b7.hex_46.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_tauM_inv_val
-- name    : GlobalTheory.CompanionTheory.Jp.Hgt.tauM_inv_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:53:23.177337+00:00
-- url     : https://prove2.me/theorems/b746ccef-6736-5ef3-9ff7-39ef5214f55f
-- title:
--   Hgt: tau M inv val
-- statement:
--   The Hgt construction uses the tau M inv val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L273-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L273-L283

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
variable {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
  [IsFractionRing O L]

theorem GlobalTheory.CompanionTheory.Jp.Hgt.tauM_inv_val (w : Lˣ) :
    ((tauM (n := n) w)⁻¹).1 = fromBlocks 1 0 0 (diagonal fun _ => ((w⁻¹ : Lˣ) : L)) := by sorry
