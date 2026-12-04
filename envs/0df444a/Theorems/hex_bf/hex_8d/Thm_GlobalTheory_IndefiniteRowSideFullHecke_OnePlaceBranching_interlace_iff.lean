-- Prove2me | Theorems.hex_bf.hex_8d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OnePlaceBranching_interlace_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.OnePlaceBranching.interlace_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:14:24.014464+00:00
-- url     : https://prove2.me/theorems/bf8da66b-7005-578e-a642-99c7d827274d
-- title:
--   One Place Branching: interlace iff
-- statement:
--   The One Place Branching construction uses the interlace iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/OnePlaceBranchStatement.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/OnePlaceBranchStatement.lean#L67-L71

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_58.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OnePlaceBranchStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlaceBranching
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col

theorem GlobalTheory.IndefiniteRowSideFullHecke.OnePlaceBranching.interlace_iff {N n : ℕ} (hN : N = n + 1) (lam : DomWeight N) (sg : DomWeight n) :
    Br.Interlace hN lam sg ↔ Formalism.MainNotions.PrimeDegreeVariant.Interlace hN.symm lam sg := by sorry
