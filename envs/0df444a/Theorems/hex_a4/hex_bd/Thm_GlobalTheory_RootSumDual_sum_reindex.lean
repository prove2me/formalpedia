-- Prove2me | Theorems.hex_a4.hex_bd.Thm_GlobalTheory_RootSumDual_sum_reindex
-- name    : GlobalTheory.RootSumDual.sum_reindex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T12:49:50.844578+00:00
-- url     : https://prove2.me/theorems/a4bdb386-371d-539b-8c2b-39ba64870627
-- title:
--   Root Sum Dual: sum reindex
-- statement:
--   The Root Sum Dual construction uses the sum reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagRootSumDualEqSymmetricEdgeSum.lean#L92-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagRootSumDualEqSymmetricEdgeSum.lean#L92-L96

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_ea.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagRootSumDualEqSymmetricEdgeSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RootSumDual

theorem GlobalTheory.RootSumDual.sum_reindex {K : Type} [CommRing K] {n ρ k : ℕ} (hn : n = 2 * ρ + k + 1) (f : Fin n → Fin n → K) :
    ∑ i, ∑ j, f i j = ∑ i, ∑ j, f (tau hn j) (tau hn i) := by sorry
