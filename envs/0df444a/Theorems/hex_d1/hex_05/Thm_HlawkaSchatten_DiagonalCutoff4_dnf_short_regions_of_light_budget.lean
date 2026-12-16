-- Prove2me | Theorems.hex_d1.hex_05.Thm_HlawkaSchatten_DiagonalCutoff4_dnf_short_regions_of_light_budget
-- name    : HlawkaSchatten.DiagonalCutoff4.dnf_short_regions_of_light_budget
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-16T10:01:20.934708+00:00
-- url     : https://prove2.me/theorems/d105dd5c-d468-54d7-8247-687abeb3e488
-- title:
--   Short-subregion form of the sharp Hlawka light-pair budget
-- statement:
--   Short-subregion form of the sharp Hlawka light-pair budget.
--
--   Let p in [log 3 / log(3/2), 16/5], q = p/(p-1), K = K_p the cyclic constant,
--   and w : Fin 4 -> R non-negative with sum_i w_i = 1, w_0 < 1/2, each light
--   weight w_i <= (2K-1)^(1-q) w_0 for i != 0, and the three light weights not all
--   equal. Write cap = w_0 (1/K)^q + (1-w_0)(2-1/K)^q, and assume cap < 2(1-w_0)
--   and cap < 1 + 2 w_i for all i.
--
--   Assume none of the following 37 short parameter regions occurs: these are the
--   disjunctive-normal-form branches of the eight long excluded regions of the
--   parent theorem, each a subregion of a region the parent excludes. (1-6) p>=11/4
--   with a light pair sum w_2+w_3 (resp. w_1+w_3, w_2+w_1) <= 1/25, or p>=14/5
--   with that pair sum <= 1/20. (7-9) p<11/4 with a pair sum <= 1/100. (10-12)
--   p<=11/4 with a pair sum <= 11/200. (13) p<=11/4, w_0>=197/400 and every light
--   ratio w_i/(1-w_0) >= 3/25. (14) p<=11/4, w_0>=239/500 and every light ratio
--   >= 19/100. (15) p>=11/4, w_0>=467/1000 and every light ratio >= 3/10. (16)
--   p<=11/4, w_0>=47/100 and every w_i >= 3/50. (17-19) p<=11/4 with a pair sum
--   <= 17/250. (20-25) p<=11/4, w_0<=47/100 and a pair sum <= 2/25 with both
--   members >= 1/50, or pair sum <= 16/125 with both members >= 1/25. (26-28)
--   w_0<=47/100 with p>=11/4 and a pair sum <= 13/100. (29-31) w_0<=47/100 with
--   68/25<=p<=11/4 and a pair sum <= 21/200. (32-34) p>=14/5, w_0<=49/100 and a
--   pair sum <= 59/500. (35-37) 1357/500<=p<=68/25, w_0<=47/100 and a pair sum
--   <= 93/1000. Here the three light pairs are (w_2,w_3), (w_1,w_3), (w_2,w_1).
--
--   Then the scalar light-pair budget holds: there exist alpha : Fin 3 -> R with
--   alpha_j >= 0 and sum_j alpha_j <= cap such that for every x : Fin 3 -> R one
--   can choose a shift h in R with
--     sum_i w_i |(c_i - h)/2|^q <= sum_j alpha_j |x_j|^q,
--   where c = (x0+x1+x2, x0-x1-x2, -x0+x1-x2, -x0-x1+x2) is the 4-dimensional
--   Hadamard-type diagonal construction.
--
--   Equivalent in strength to the parent, but states the excluded set as a union of
--   short pieces so each can be proved separately.
-- source:
--   Reduction child of HlawkaSchatten.DiagonalCutoff4.dnf_short_regions_of_light_budget's parent theorem 6fb18ac8-a24d-5036-9906-fa06da1e4ad5: the eight long excluded parameter regions are expanded to 37 short conjunctive subregions. Official Hlawka proof https://prove2.me/theorems/d3436a5a-57c7-5968-9aa7-33178bbdd84d in mission https://prove2.me/missions/8bd305ac-af51-4e25-b5da-91b56a28b99a.

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction

theorem HlawkaSchatten.DiagonalCutoff4.dnf_short_regions_of_light_budget :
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
        
        ¬((11/4:ℝ)≤p ∧ (w 2+w 3)≤(1/25:ℝ)) →
        ¬((11/4:ℝ)≤p ∧ (14/5:ℝ)≤p ∧ (w 2+w 3)≤(1/20:ℝ)) →
        ¬((11/4:ℝ)≤p ∧ (w 1+w 3)≤(1/25:ℝ)) →
        ¬((11/4:ℝ)≤p ∧ (14/5:ℝ)≤p ∧ (w 1+w 3)≤(1/20:ℝ)) →
        ¬((11/4:ℝ)≤p ∧ (w 2+w 1)≤(1/25:ℝ)) →
        ¬((11/4:ℝ)≤p ∧ (14/5:ℝ)≤p ∧ (w 2+w 1)≤(1/20:ℝ)) →
        ¬(p<(11/4:ℝ) ∧ (w 2+w 3)≤(1/100:ℝ)) →
        ¬(p<(11/4:ℝ) ∧ (w 1+w 3)≤(1/100:ℝ)) →
        ¬(p<(11/4:ℝ) ∧ (w 2+w 1)≤(1/100:ℝ)) →
        ¬(p≤(11/4:ℝ) ∧ (w 2+w 3)≤(11/200:ℝ)) →
        ¬(p≤(11/4:ℝ) ∧ (w 1+w 3)≤(11/200:ℝ)) →
        ¬(p≤(11/4:ℝ) ∧ (w 2+w 1)≤(11/200:ℝ)) →
        ¬(p≤(11/4:ℝ) ∧ (197/400:ℝ)≤w 0 ∧ ∀ i : Fin 4, i≠0 → (3/25:ℝ)≤w i/(1-w 0)) →
        ¬(p≤(11/4:ℝ) ∧ (239/500:ℝ)≤w 0 ∧ ∀ i : Fin 4, i≠0 → (19/100:ℝ)≤w i/(1-w 0)) →
        ¬((11/4:ℝ)≤p ∧ (467/1000:ℝ)≤w 0 ∧ ∀ i : Fin 4, i≠0 → (3/10:ℝ)≤w i/(1-w 0)) →
        ¬(p≤(11/4:ℝ) ∧ (47/100:ℝ)≤w 0 ∧ ∀ i : Fin 4, i≠0 → (3/50:ℝ)≤w i) →
        ¬(p≤(11/4:ℝ) ∧ (w 2+w 3)≤(17/250:ℝ)) →
        ¬(p≤(11/4:ℝ) ∧ (w 1+w 3)≤(17/250:ℝ)) →
        ¬(p≤(11/4:ℝ) ∧ (w 2+w 1)≤(17/250:ℝ)) →
        ¬(p≤(11/4:ℝ) ∧ w 0≤(47/100:ℝ) ∧ (w 2+w 3)≤(2/25:ℝ) ∧ (1/50:ℝ)≤w 2 ∧ (1/50:ℝ)≤w 3) →
        ¬(p≤(11/4:ℝ) ∧ w 0≤(47/100:ℝ) ∧ (w 2+w 3)≤(16/125:ℝ) ∧ (1/25:ℝ)≤w 2 ∧ (1/25:ℝ)≤w 3) →
        ¬(p≤(11/4:ℝ) ∧ w 0≤(47/100:ℝ) ∧ (w 1+w 3)≤(2/25:ℝ) ∧ (1/50:ℝ)≤w 1 ∧ (1/50:ℝ)≤w 3) →
        ¬(p≤(11/4:ℝ) ∧ w 0≤(47/100:ℝ) ∧ (w 1+w 3)≤(16/125:ℝ) ∧ (1/25:ℝ)≤w 1 ∧ (1/25:ℝ)≤w 3) →
        ¬(p≤(11/4:ℝ) ∧ w 0≤(47/100:ℝ) ∧ (w 2+w 1)≤(2/25:ℝ) ∧ (1/50:ℝ)≤w 2 ∧ (1/50:ℝ)≤w 1) →
        ¬(p≤(11/4:ℝ) ∧ w 0≤(47/100:ℝ) ∧ (w 2+w 1)≤(16/125:ℝ) ∧ (1/25:ℝ)≤w 2 ∧ (1/25:ℝ)≤w 1) →
        ¬(w 0≤(47/100:ℝ) ∧ (11/4:ℝ)≤p ∧ (w 2+w 3)≤(13/100:ℝ)) →
        ¬(w 0≤(47/100:ℝ) ∧ (11/4:ℝ)≤p ∧ (w 1+w 3)≤(13/100:ℝ)) →
        ¬(w 0≤(47/100:ℝ) ∧ (11/4:ℝ)≤p ∧ (w 2+w 1)≤(13/100:ℝ)) →
        ¬(w 0≤(47/100:ℝ) ∧ (68/25:ℝ)≤p ∧ p≤(11/4:ℝ) ∧ (w 2+w 3)≤(21/200:ℝ)) →
        ¬(w 0≤(47/100:ℝ) ∧ (68/25:ℝ)≤p ∧ p≤(11/4:ℝ) ∧ (w 1+w 3)≤(21/200:ℝ)) →
        ¬(w 0≤(47/100:ℝ) ∧ (68/25:ℝ)≤p ∧ p≤(11/4:ℝ) ∧ (w 2+w 1)≤(21/200:ℝ)) →
        ¬((14/5:ℝ)≤p ∧ w 0≤(49/100:ℝ) ∧ (w 2+w 3)≤(59/500:ℝ)) →
        ¬((14/5:ℝ)≤p ∧ w 0≤(49/100:ℝ) ∧ (w 1+w 3)≤(59/500:ℝ)) →
        ¬((14/5:ℝ)≤p ∧ w 0≤(49/100:ℝ) ∧ (w 2+w 1)≤(59/500:ℝ)) →
        ¬((1357/500:ℝ)≤p ∧ p≤(68/25:ℝ) ∧ w 0≤(47/100:ℝ) ∧ (w 2+w 3)≤(93/1000:ℝ)) →
        ¬((1357/500:ℝ)≤p ∧ p≤(68/25:ℝ) ∧ w 0≤(47/100:ℝ) ∧ (w 1+w 3)≤(93/1000:ℝ)) →
        ¬((1357/500:ℝ)≤p ∧ p≤(68/25:ℝ) ∧ w 0≤(47/100:ℝ) ∧ (w 2+w 1)≤(93/1000:ℝ)) →
        ∃ α : Fin 3 → ℝ, (∀ j, 0≤α j) ∧
          (∑ j,α j)≤w 0*(1/K)^q+(1-w 0)*(2-1/K)^q ∧
          ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
            let c : Fin 4 → ℝ :=
              ![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2]
            (∑ i,w i*|(c i-h)/2|^q)≤∑ j,α j*|x j|^q := by sorry
