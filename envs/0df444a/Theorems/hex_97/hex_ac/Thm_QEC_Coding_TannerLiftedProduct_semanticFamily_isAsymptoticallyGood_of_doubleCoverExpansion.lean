-- Prove2me | Theorems.hex_97.hex_ac.Thm_QEC_Coding_TannerLiftedProduct_semanticFamily_isAsymptoticallyGood_of_doubleCoverExpansion
-- name    : QEC.Coding.TannerLiftedProduct.semanticFamily_isAsymptoticallyGood_of_doubleCoverExpansion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T12:22:01.416823+00:00
-- url     : https://prove2.me/theorems/97ac6bb2-31b2-466a-b5bc-e6b1ec384a63
-- title:
--   Tanner Lifted Product: semantic Family is Asymptotically Good of double Cover Expansion
-- statement:
--   The semantic Tanner family is asymptotically good once the same local
--   codes work in both orientations and the labelled double covers have a
--   uniform positive expansion constant and a radius linear in the resulting
--   block length.  Every conclusion is derived from construction data: neither
--   LDPC locality, rate, distance, nor asymptotic goodness is an input.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/TannerFamily.lean#L417-L469
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/TannerFamily.lean#L417-L469

import Definitions.hex_e0.hex_0b.Def_QEC_Coding_ExpanderCodes_TannerPairExistence
import Definitions.hex_6f.hex_e8.Def_QEC_Coding_QLDPC_AsymptoticallyGoodFamily
import Definitions.hex_d0.hex_18.Def_QEC_Coding_ExpanderCodes_TannerFamily
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
universe u
variable {A F W R R' : Type u} {G : A → Type u}
variable [Field F] [Fintype F]
variable [Fintype W] [DecidableEq W]
variable [Fintype R] [DecidableEq R]
variable [Fintype R'] [DecidableEq R']
variable [∀ a, Group (G a)] [∀ a, Fintype (G a)]
variable [∀ a, DecidableEq (G a)]
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_4063ed27f1_34
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_4063ed27f1_35

theorem QEC.Coding.TannerLiftedProduct.semanticFamily_isAsymptoticallyGood_of_doubleCoverExpansion
    (label : ∀ a, W → G a) (h : Matrix R W F) (h' : Matrix R' W F)
    (hW : 0 < Fintype.card W)
    (hGroupCofinal : ∀ N : Nat, ∃ a : A, N ≤ Fintype.card (G a))
    (hRank : h.rank = Fintype.card R)
    (h'Rank : h'.rank = Fintype.card R')
    (d m s : Nat) (beta : ℝ)
    (hProductExpand : ProductExpansion.ProductExpanding h
      (ProductExpansion.generatorImageParityCheck h') s (2 * m) beta)
    (hProductExpandReverse : ProductExpansion.ProductExpanding h'
      (ProductExpansion.generatorImageParityCheck h) s (2 * m) beta)
    (hDistance : ∀ x : Word F W,
      x ∈ (ProductExpansion.parityCheckCode h).carrier → x ≠ 0 →
      d ≤ HammingWeight x)
    (hDistanceReverse : ∀ x : Word F W,
      x ∈ (ProductExpansion.parityCheckCode h').carrier → x ≠ 0 →
      d ≤ HammingWeight x)
    (hLength : d ≤ Fintype.card W)
    (hTwo : 2 ≤ Fintype.card W) (hFour : 4 ≤ d)
    (hDistanceScale : 4 * m ≤ d)
    (hRectangleScale : 4 * s ≤ m * d)
    (hBudget : 4 * (m : ℝ) + 2 ≤ beta * Fintype.card W)
    (radius : A → Nat) (lambda : ℝ) (hLambda : 0 < lambda)
    (hBase : ∀ a, SmallSetExpansion.IsSmallSetEdgeExpanding
      (rightDoubleCoverGraph (label a)) (radius a) lambda)
    (hVerticalThreshold : (2 * m : ℝ) + lambda ≤ d)
    (hEdgeThreshold : 2 * (2 * lambda) ≤ m)
    (hFaceThreshold :
      2 * (((Nat.log 2 (2 * Fintype.card W) + 1 : Nat) : ℝ) *
        (8 * lambda ^ 2)) ≤ s)
    (rate : ℝ) (hRatePositive : 0 < rate)
    (hRatio :
      2 * ((Fintype.card R : ℝ) + Fintype.card R') * Fintype.card W ≤
        (1 - rate) *
          ((Fintype.card W : ℝ) ^ 2 +
            4 * Fintype.card R * Fintype.card R'))
    (relativeDistance : ℝ) (hRelativeDistancePositive : 0 < relativeDistance)
    (hRelative : ∀ a,
      relativeDistance * ((semanticPresentation (label a) h h').blockLength : ℝ) ≤
        (radius a / (2 * Fintype.card W) + 1 : Nat)) :
    QEC.QLDPC.IsAsymptoticallyGoodQLDPCFamily
      (semanticFamily label h h' hW hGroupCofinal) := by sorry
