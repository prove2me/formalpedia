-- Prove2me | Theorems.hex_59.hex_f2.Thm_GlobalTheory_BranchLogBound_kap_bounds
-- name    : GlobalTheory.BranchLogBound.kap_bounds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:14:08.681869+00:00
-- url     : https://prove2.me/theorems/59f21437-17c6-55d7-8ab3-d213dd93c57c
-- title:
--   Branch Log Bound: kap bounds
-- statement:
--   The Branch Log Bound construction uses the kap bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthNormLogBound.lean#L97-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthNormLogBound.lean#L97-L108

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_e8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthNormLogBoundIffOrthBound
import Definitions.hex_1f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingListCharacterProduct
import Definitions.hex_99.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InitMinorNeZeroOfStrictMono
import Definitions.hex_29.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthNormLogBound
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col GlobalTheory.BrCompare GlobalTheory.BrCompare.Shift
noncomputable section
open GlobalTheory GlobalTheory.BranchLogBound
variable {n : ℕ} {lam : DomWeight (n + 1)} {sg : DomWeight n}

theorem GlobalTheory.BranchLogBound.kap_bounds (h : Br.Interlace rfl lam sg) :
    0 < Br.kapBr ℝ rfl lam sg ∧ Br.kapBr ℝ rfl lam sg ≤ weylProd (lamZ (lamN lam)) := by sorry
