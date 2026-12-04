-- Prove2me | Theorems.hex_c1.hex_d1.Thm_GlobalTheory_ColRows_LastSideProof_dOne_le
-- name    : GlobalTheory.ColRows.LastSideProof.dOne_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:18:45.120143+00:00
-- url     : https://prove2.me/theorems/c1d1d8d9-340c-5406-8963-0d538b2b2999
-- title:
--   Last Side Proof: d One le
-- statement:
--   The Last Side Proof construction uses the d One le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LastSideLogBound.lean#L49-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LastSideLogBound.lean#L49-L74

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

theorem GlobalTheory.ColRows.LastSideProof.dOne_le {N n : ℕ} (hN : N = n + 1) (lam : DomWeight N) (sg : DomWeight n) (p : ℕ) (hp0 : 0 < p) (hpn : p < n) :
    GlobalTheory.IndefiniteRowSideFullHecke.OrthogonalNormSquareSum.dOne hN lam sg ≤ 2 * Br.d0 hN lam sg + (ext lam 1 - ext lam p) + (ext lam (p + 1) - ext lam n) := by sorry
