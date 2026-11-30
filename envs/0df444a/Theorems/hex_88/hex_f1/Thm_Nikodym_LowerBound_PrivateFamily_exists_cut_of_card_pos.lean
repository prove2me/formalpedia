-- Prove2me | Theorems.hex_88.hex_f1.Thm_Nikodym_LowerBound_PrivateFamily_exists_cut_of_card_pos
-- name    : Nikodym.LowerBound.PrivateFamily.exists_cut_of_card_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:51:24.639834+00:00
-- url     : https://prove2.me/theorems/88f1788f-98e8-54b0-82ae-823ab8eec26d
-- title:
--   Private Family: exists cut of card pos
-- statement:
--   Blueprint C04: `PrivateFamily.exists_cut` with the nonemptiness of the family stated as
--   `0 < L = Fintype.card E`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/InterpolationCut.lean#L118-L126
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/InterpolationCut.lean#L118-L126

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

theorem Nikodym.LowerBound.PrivateFamily.exists_cut_of_card_pos (H : AlgebraInterface K d) (P : PrivateFamily F d E)
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : I.IsPrime) (hd : 2 ≤ d) (hk : 1 ≤ quotDim I)
    (hIP : ∀ e, I ≤ P.lineIdeal (K := K) e) (hE : 0 < Fintype.card E) {r : ℕ}
    (hr : 8 * d ^ 2 ≤ r) (hrq : r ≤ Fintype.card F)
    (hL : 8 * d ^ 2 * (degree I * Fintype.card F ^ quotDim I) < r * Fintype.card E) :
    ∃ g : MvPolynomial (Fin d) K, g ∉ I ∧ g.totalDegree ≤ r * (Fintype.card F - 1) - 1 ∧
      (∀ e, g ∈ P.lineIdeal (K := K) e) ∧ I ⊔ Ideal.span {g} ≠ ⊤ := by sorry
