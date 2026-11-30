-- Prove2me | Theorems.hex_b9.hex_d6.Thm_GlobalTheory_HermitianGauss_card_pts
-- name    : GlobalTheory.HermitianGauss.card_pts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T14:20:15.648796+00:00
-- url     : https://prove2.me/theorems/b9d6dfaa-24cb-4f6b-8b86-30c4e57821b7
-- title:
--   Hermitian Gauss: card pts
-- statement:
--   The Hermitian Gauss construction uses the card pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussSumNondegenerateFiniteHermitianModule.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussSumNondegenerateFiniteHermitianModule.lean#L18-L20

import Mathlib
import Definitions.hex_2f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsHeisTrivial
import Definitions.hex_c5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumEqZeroAddUnits
import Definitions.hex_41.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussSumNondegenerateFiniteHermitianModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical GlobalTheory.FinWeil
open scoped BigOperators
open GlobalTheory GlobalTheory.HermitianGauss
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Fintype M]

theorem GlobalTheory.HermitianGauss.card_pts (B : Submodule R M) : (pts B).card = Nat.card B := by sorry
