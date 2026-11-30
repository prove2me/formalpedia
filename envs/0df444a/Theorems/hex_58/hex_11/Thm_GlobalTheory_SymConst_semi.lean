-- Prove2me | Theorems.hex_58.hex_11.Thm_GlobalTheory_SymConst_semi
-- name    : GlobalTheory.SymConst.semi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:31:52.16807+00:00
-- url     : https://prove2.me/theorems/5811b620-0d89-58e5-9514-d6eea0818c8f
-- title:
--   Sym Const: semi
-- statement:
--   The Sym Const construction uses the semi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryThetaConstantEqInverseDeterminantPhase.lean#L208-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryThetaConstantEqInverseDeterminantPhase.lean#L208-L241

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_7f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumQuotientNonnegOfSwapConj
import Definitions.hex_cd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PullEqGaussSmulIntertwiner
import Definitions.hex_fb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryThetaConstantEqInverseDeterminantPhase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.SymConst
variable {D : D7} {N N' : ℕ}

theorem GlobalTheory.SymConst.semi (T : Tor D) (A : AddSubgroup (VC D N N')) (hq : ∀ x ∈ A, ∃ m : ℤ, qH D T x = m)
    (th : VC D N N' → ℂ) (hth : th ∈ ThSp D T A) (h0 : th ≠ 0) :
    ∀ x ∈ A, ∀ y ∈ A, ∃ k : ℤ, qH D T (x + y) = qH D T x + qH D T y - (Hf D T x y).im + 2 * k := by sorry
