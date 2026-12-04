-- Prove2me | Theorems.hex_9d.hex_57.Thm_GlobalTheory_ColRows_LastSideProof_uW_last
-- name    : GlobalTheory.ColRows.LastSideProof.uW_last
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:26:08.612462+00:00
-- url     : https://prove2.me/theorems/9d576545-fe09-5f30-ac48-45a86b7c0cdf
-- title:
--   Last Side Proof: u W last
-- statement:
--   The Last Side Proof construction uses the u W last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LastSideLogBound.lean#L273-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LastSideLogBound.lean#L273-L276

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

theorem GlobalTheory.ColRows.LastSideProof.uW_last (N : NumDatum) (δ : Code N) (z : RPl N.R) (h : N.R.k - 1 < N.R.k) :
    N.uW δ z ⟨N.R.k - 1, h⟩ = (N.hc z).u ⟨N.R.k - 1, h⟩ := by sorry
