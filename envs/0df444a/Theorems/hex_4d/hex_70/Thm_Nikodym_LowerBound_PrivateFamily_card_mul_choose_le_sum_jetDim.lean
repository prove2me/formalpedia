-- Prove2me | Theorems.hex_4d.hex_70.Thm_Nikodym_LowerBound_PrivateFamily_card_mul_choose_le_sum_jetDim
-- name    : Nikodym.LowerBound.PrivateFamily.card_mul_choose_le_sum_jetDim
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:50:29.773529+00:00
-- url     : https://prove2.me/theorems/4d70abca-5f23-5a97-8e34-1f4f5807412a
-- title:
--   Private Family: card mul choose le sum jet Dim
-- statement:
--   Blueprint C04: each anchor of a private family on the prime `I` saves at least
--   `c = (r + k - 1).choose k` jet conditions, so `L * c ≤ ∑_{b ∈ B₀} j_{I, ι b}(r)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/InterpolationCut.lean#L60-L68
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/InterpolationCut.lean#L60-L68

import Definitions.hex_ec.hex_a5.Def_Nikodym_LowerBound_Grid_OmittedConditions
import Definitions.hex_b0.hex_0b.Def_Nikodym_LowerBound_Hilbert_Gap
import Definitions.hex_84.hex_7a.Def_Nikodym_LowerBound_Lines_Vanishing
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_47.hex_93.Def_Nikodym_LowerBound_InterpolationCut
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ} {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable {E : Type*} [Fintype E]
open Nikodym.LowerBound.PrivateFamily
omit [Fintype F]

theorem Nikodym.LowerBound.PrivateFamily.card_mul_choose_le_sum_jetDim (H : AlgebraInterface K d) (P : PrivateFamily F d E)
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : I.IsPrime)
    (hIP : ∀ e, I ≤ P.lineIdeal (K := K) e) {r : ℕ} (hr : 1 ≤ r) :
    Fintype.card E * (r + quotDim I - 1).choose (quotDim I) ≤
      ∑ b ∈ P.anchors, jetDim I (liftPt b) r := by sorry
