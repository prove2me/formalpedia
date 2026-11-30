-- Prove2me | Theorems.hex_96.hex_45.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_det_diagU
-- name    : GlobalTheory.CompanionTheory.Jp.Hgt.det_diagU
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:53:27.330196+00:00
-- url     : https://prove2.me/theorems/96452173-7767-51b1-b323-6eb21ee38639
-- title:
--   Hgt: det diag U
-- statement:
--   The Hgt construction uses the det diag U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L266-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L266-L271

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

theorem GlobalTheory.CompanionTheory.Jp.Hgt.det_diagU (δ : Fin n → Lˣ) : Matrix.GeneralLinearGroup.det (diagU δ) = ∏ j, δ j := by sorry
