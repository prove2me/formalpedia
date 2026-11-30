-- Prove2me | Theorems.hex_86.hex_f8.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_lower_right
-- name    : GlobalTheory.CompanionTheory.Jp.Hgt.lower_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:54:53.748659+00:00
-- url     : https://prove2.me/theorems/86f8fb34-c88f-51c1-b999-1e02e832145d
-- title:
--   Hgt: lower right
-- statement:
--   The Hgt construction uses the lower right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L291-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L291-L295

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

theorem GlobalTheory.CompanionTheory.Jp.Hgt.lower_right (κ : GL (Ix n) O) (w : Lˣ) (j c : Fin n) :
    (inL κ * (tauM w)⁻¹).1 (Sum.inr j) (Sum.inr c) = algebraMap O L (dBlk κ j c) * ((w⁻¹ : Lˣ) : L) := by sorry
