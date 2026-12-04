-- Prove2me | Theorems.hex_5c.hex_ae.Thm_GlobalTheory_BranchLogBound_c_bounds
-- name    : GlobalTheory.BranchLogBound.c_bounds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:00:45.980807+00:00
-- url     : https://prove2.me/theorems/5caeddad-f98e-5e64-9ac9-179706c69f43
-- title:
--   Branch Log Bound: c bounds
-- statement:
--   The Branch Log Bound construction uses the c bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthNormLogBound.lean#L133-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthNormLogBound.lean#L133-L149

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

theorem GlobalTheory.BranchLogBound.c_bounds (h : Br.Interlace rfl lam sg) {A : ℝ} (hA : ((lam.spread : ℤ) : ℝ) ≤ A) :
    Br.cBr rfl lam sg ≠ 0 ∧ |((Br.cBr rfl lam sg : ℤ) : ℝ)| ≤ A ^ (n * (GlobalTheory.IndefiniteRowSideFullHecke.OrthogonalNormSquareSum.dOne rfl lam sg).toNat) := by sorry
