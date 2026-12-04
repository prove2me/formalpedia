-- Prove2me | Theorems.hex_56.hex_a3.Thm_GlobalTheory_ColRows_LastSideProof_first_difference_head_le
-- name    : GlobalTheory.ColRows.LastSideProof.first_difference_head_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:18:45.922871+00:00
-- url     : https://prove2.me/theorems/56a3d579-cd13-53d9-a908-1cabb2904ec4
-- title:
--   Last Side Proof: first difference head le
-- statement:
--   The Last Side Proof construction uses the first difference head le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LastSideLogBound.lean#L32-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LastSideLogBound.lean#L32-L47

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_93.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsInterlaceSameShift
import Definitions.hex_6d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastSideLogBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
open GlobalTheory GlobalTheory.ColRows GlobalTheory.ColRows.LastSideProof

theorem GlobalTheory.ColRows.LastSideProof.first_difference_head_le {N n : ℕ} (hN : N = n + 1) (lam : DomWeight N) (sg : DomWeight n) (hI : Br.Interlace hN lam sg) :
    ∀ p, 1 ≤ p → p ≤ n → ∑ i ∈ Finset.range p, (ext sg i - ext lam (i + 1)) ≤ ext sg 0 - ext lam p := by sorry
