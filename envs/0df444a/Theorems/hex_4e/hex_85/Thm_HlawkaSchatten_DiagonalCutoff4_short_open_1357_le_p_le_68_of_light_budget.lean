-- Prove2me | Theorems.hex_4e.hex_85.Thm_HlawkaSchatten_DiagonalCutoff4_short_open_1357_le_p_le_68_of_light_budget
-- name    : HlawkaSchatten.DiagonalCutoff4.short_open_1357_le_p_le_68_of_light_budget
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-16T13:58:13.527291+00:00
-- url     : https://prove2.me/theorems/4e854f14-ec3f-54ef-a659-7dd3e6da9813
-- title:
--   Open-region slice 1357/500 <= p <= 68/25 of the sharp Hlawka light-pair budget
-- statement:
--   Shorter p-interval subregion of the sharp Hlawka light-pair budget.
--
--   Same common hypotheses and conclusion as the parent theorem, but restricted to the parameter slice 1357/500 <= p <= 68/25 (within the parent's p-range).
--
--   In this slice, the excluded regions R1 have a p-guard incompatible with the slice and are therefore automatically excluded, so only the regions R2, R3, R4, R5, R6, R7, R8 need to be excluded explicitly.  Hence this is a shorter statement of a genuine subregion of the parent's open (unproven) region.  The conclusion is the scalar light-pair budget: existence of alpha : Fin 3 -> R with alpha_j >= 0, sum_j alpha_j <= cap and, for every x : Fin 3 -> R, a shift h with sum_i w_i |(c_i-h)/2|^q <= sum_j alpha_j |x_j|^q.
-- source:
--   Reduction child of HlawkaSchatten.DiagonalCutoff4.sharp_light_budget_outside_light_ratios_wider_head_and_lower_exponent (https://prove2.me/theorems/6fb18ac8-a24d-5036-9906-fa06da1e4ad5): the open parameter region is cut by p-intervals; in each interval the excluded regions whose p-guard is impossible are dropped, giving a shorter subregion statement. Official Hlawka proof https://prove2.me/theorems/d3436a5a-57c7-5968-9aa7-33178bbdd84d in mission https://prove2.me/missions/8bd305ac-af51-4e25-b5da-91b56a28b99a.

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction

theorem HlawkaSchatten.DiagonalCutoff4.short_open_1357_le_p_le_68_of_light_budget :
∀ p : ℝ, Real.log 3/Real.log (3/2)≤p → p≤(16/5:ℝ) →
      ∀ w : Fin 4 → ℝ,
        (∀ i, 0≤w i) → (∑ i,w i)=1 → w 0<1/2 →
        (∀ i, i≠0 → w i≤(2*cyclicConstant p-1)^(1-p/(p-1))*w 0) →
        ¬(w 1=w 2 ∧ w 2=w 3) →
        let q := p/(p-1)
        let K := cyclicConstant p
        let cap := w 0*(1/K)^q+(1-w 0)*(2-1/K)^q
        cap < 2*(1-w 0) →
        (∀ i, cap < 1+2*w i) →
        (1357/500:ℝ) ≤ p ∧ p ≤ (68/25:ℝ) →
        ¬(p<(11/4:ℝ) ∧
          (w 2+w 3≤1/100 ∨ w 1+w 3≤1/100 ∨ w 2+w 1≤1/100)) →
        ¬(p≤(11/4:ℝ) ∧
          ((w 2+w 3≤11/200 ∨ w 1+w 3≤11/200 ∨ w 2+w 1≤11/200) ∨
            ((197/400:ℝ)≤w 0 ∧ ∀ i : Fin 4, i≠0 → (3/25:ℝ)≤w i/(1-w 0)))) →
        ¬((p≤(11/4:ℝ) ∧ (239/500:ℝ)≤w 0 ∧
          (∀ i : Fin 4, i≠0 → (19/100:ℝ)≤w i/(1-w 0))) ∨
        ((11/4:ℝ)≤p ∧ (467/1000:ℝ)≤w 0 ∧
          ∀ i : Fin 4, i≠0 → (3/10:ℝ)≤w i/(1-w 0))) →
        ¬(p≤(11/4:ℝ) ∧ (47/100:ℝ)≤w 0 ∧ ∀ i : Fin 4, i≠0 → (3/50:ℝ)≤w i) →
        ¬(p≤(11/4:ℝ) ∧ ((w 2+w 3≤17/250 ∨ w 1+w 3≤17/250 ∨ w 2+w 1≤17/250) ∨
            (w 0≤47/100 ∧ (((w 2+w 3≤2/25 ∧ (1/50:ℝ)≤w 2 ∧ (1/50:ℝ)≤w 3) ∨
                  (w 2+w 3≤16/125 ∧ (1/25:ℝ)≤w 2 ∧ (1/25:ℝ)≤w 3)) ∨
                ((w 1+w 3≤2/25 ∧ (1/50:ℝ)≤w 1 ∧ (1/50:ℝ)≤w 3) ∨
                  (w 1+w 3≤16/125 ∧ (1/25:ℝ)≤w 1 ∧ (1/25:ℝ)≤w 3)) ∨
                ((w 2+w 1≤2/25 ∧ (1/50:ℝ)≤w 2 ∧ (1/50:ℝ)≤w 1) ∨
                  (w 2+w 1≤16/125 ∧ (1/25:ℝ)≤w 2 ∧ (1/25:ℝ)≤w 1)))))) →
        ¬(w 0≤47/100 ∧
          (((11/4:ℝ)≤p ∧ (w 2+w 3≤13/100 ∨ w 1+w 3≤13/100 ∨ w 2+w 1≤13/100)) ∨
           ((68/25:ℝ)≤p ∧ p≤11/4 ∧ (w 2+w 3≤21/200 ∨ w 1+w 3≤21/200 ∨ w 2+w 1≤21/200)))) →
        ¬(((14/5:ℝ)≤p ∧ w 0≤49/100 ∧
          (w 2+w 3≤59/500 ∨ w 1+w 3≤59/500 ∨ w 2+w 1≤59/500)) ∨
         ((1357/500:ℝ)≤p ∧ p≤68/25 ∧ w 0≤47/100 ∧
          (w 2+w 3≤93/1000 ∨ w 1+w 3≤93/1000 ∨ w 2+w 1≤93/1000))) →
        ∃ α : Fin 3 → ℝ, (∀ j, 0≤α j) ∧
          (∑ j,α j)≤w 0*(1/K)^q+(1-w 0)*(2-1/K)^q ∧
          ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
            let c : Fin 4 → ℝ :=
              ![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2]
            (∑ i,w i*|(c i-h)/2|^q)≤∑ j,α j*|x j|^q := by sorry
