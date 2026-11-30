-- Prove2me | Theorems.hex_ce.hex_15.Thm_GlobalTheory_SymConst_gauss_nonneg
-- name    : GlobalTheory.SymConst.gauss_nonneg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:31:46.294444+00:00
-- url     : https://prove2.me/theorems/ce15744b-8129-5a69-8008-389916defa91
-- title:
--   Sym Const: gauss nonneg
-- statement:
--   The Sym Const construction uses the gauss nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryThetaConstantEqInverseDeterminantPhase.lean#L39-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryThetaConstantEqInverseDeterminantPhase.lean#L39-L192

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

theorem GlobalTheory.SymConst.gauss_nonneg {V : Type} [AddCommGroup V] [Module ℂ V] (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (hH : ∀ x y, H y x = (starRingEnd ℂ) (H x y)) (s : ℝ) (A : AddSubgroup V) (hFG : A.FG)
    (hint : ∀ x ∈ A, ∀ y ∈ A, ∃ n : ℤ, (H x y).im = n)
    (hsd : ∀ x, (∀ y ∈ A, ∃ n : ℤ, (H x y).im = n) → x ∈ A)
    (hq : ∀ x ∈ A, ∃ n : ℤ, s * (H x x).re = n)
    (hsemi : ∀ x ∈ A, ∀ y ∈ A, ∃ k : ℤ,
      s * (H (x + y) (x + y)).re = s * (H x x).re + s * (H y y).re - (H x y).im + 2 * k)
    (a C : V →ₗ[ℂ] V) (ha : ∀ x y, H (a x) (a y) = H x y)
    (hC : ∀ x, C (x - a x) = (1 / 2 : ℂ) • (x + a x)) (hsurj : ∀ x, ∃ z, x = z - a z)
    (m : ℕ) (hm0 : 0 < m) (hm : ∀ x ∈ A, ∃ y ∈ A, a y ∈ A ∧ m • x = y - a y)
    (P S L B : V →ₗ[ℂ] V) (hPS : ∀ x ∈ A, P x ∈ A ∧ S x ∈ A) (hPP : ∀ x, P (P x) = P x)
    (hPH : ∀ x y, H (P x) y = H x (P y)) (hSS : ∀ x, S (S x) = x) (hSH : ∀ x y, H (S x) (S y) = H x y)
    (hSP : ∀ x, S (P x) = S x - P (S x)) (hPa : ∀ x, P (a x) = a (P x)) (hSa : ∀ x, S (a x) = a (S x))
    (hLB : ∀ x ∈ A, L x ∈ A ∧ B x ∈ A) (hLa : ∀ x, L (a x) = a (L x)) (hLP : ∀ x, L (P x) = P (L x))
    (hLH : ∀ x y, H (L x) (L y) = -H x y + (4 * m : ℕ) * H (B x) y) :
    ∃ r : ℝ, 0 ≤ r ∧ ∑ᶠ q : A ⧸ (subLa m A).addSubgroupOf A,
      (-1 : ℂ) ^ (round (s * (H ((q.out : A) : V) ((q.out : A) : V)).re)) *
        Complex.exp (-(Real.pi : ℂ) * H (C ((q.out : A) : V)) ((q.out : A) : V)) = r := by sorry
