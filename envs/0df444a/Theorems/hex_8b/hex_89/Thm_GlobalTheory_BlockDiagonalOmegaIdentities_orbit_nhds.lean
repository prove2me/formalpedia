-- Prove2me | Theorems.hex_8b.hex_89.Thm_GlobalTheory_BlockDiagonalOmegaIdentities_orbit_nhds
-- name    : GlobalTheory.BlockDiagonalOmegaIdentities.orbit_nhds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:44:26.846476+00:00
-- url     : https://prove2.me/theorems/8b897e2c-bd15-5cc8-ba5f-b7fce4acae99
-- title:
--   Block Diagonal Omega Identities: orbit nhds
-- statement:
--   The Block Diagonal Omega Identities construction uses the orbit nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusReciprocityUnitary.lean#L63-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusReciprocityUnitary.lean#L63-L80

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_a9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatBoxDecomposition
import Definitions.hex_be.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabilizerSchwartzBruhat
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_1f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusReciprocityUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WeilM GlobalTheory.SplitFlip GlobalTheory.RankCoinv MeasureTheory ValuativeRel
open scoped Matrix
open GlobalTheory GlobalTheory.BlockDiagonalOmegaIdentities
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.BlockDiagonalOmegaIdentities.orbit_nhds (a b : ℕ) (S : Set (GL (Fin (a + b)) k)) (hS : IsOpen S) (h1 : 1 ∈ S) :
    ∃ U ∈ nhds (GlobalTheory.SplitFlip.X0 k (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))), ∀ c ∈ U, ∃ M ∈ S,
      GlobalTheory.SplitFlip.X0 k (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b)) * M.val = c := by sorry
