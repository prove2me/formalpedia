-- Prove2me | Theorems.hex_53.hex_17.Thm_GlobalTheory_ColRows_exists_htNums_of_kerSide_lastSide
-- name    : GlobalTheory.ColRows.exists_htNums_of_kerSide_lastSide
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:26:50.035288+00:00
-- url     : https://prove2.me/theorems/5317531e-a5b8-51da-9f91-1ed79e89ff83
-- title:
--   Col Rows: exists ht Nums of ker Side last Side
-- statement:
--   The Col Rows construction uses the exists ht Nums of ker Side last Side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHtNumsOfKerSideLastSide.lean#L11-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHtNumsOfKerSideLastSide.lean#L11-L26

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_63.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHtNumsOfKerSideLastSide
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
open GlobalTheory GlobalTheory.ColRows

theorem GlobalTheory.ColRows.exists_htNums_of_kerSide_lastSide :
    ∀ (J Pl Emb : Type) [Fintype J] [Fintype Pl] [DecidableEq Pl] [Fintype Emb] (R : RecNums J Pl) (C CT A : ℝ)
      (P : (J → Emb → ℝ) → Prop), 0 ≤ C → 0 ≤ CT → 2 * (16 + CT) ≤ R.Ch → 6 * C + 1 + 2 * C * C ≤ R.Ch →
      4 * C * (CT + C) ≤ R.Ch → KerSide R Emb C P → LastSide R CT A →
      ∃ hn : HtNums R Emb, hn.hPn = A ∧ P hn.sz := by sorry
