-- Prove2me | Theorems.hex_af.hex_f0.Thm_EmulationTimeReadout_full_gap_iff_no_long_alternation
-- name    : EmulationTimeReadout.full_gap_iff_no_long_alternation
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-05T00:11:31.227265+00:00
-- url     : https://prove2.me/theorems/aff0fad9-829c-5acf-8a9c-d7ed7566e0c7
-- title:
--   How many decision changes across ordered time bins preserve full total variation?
-- statement:
--   Let p and q be arbitrary probability mass functions on n+1 ordered bins of a first-response-time record. The final bin may mean no response by the end of observation. A deterministic binary rule accepts or rejects each bin and changes its answer at most b times between adjacent bins. Show that some such rule attains the full total variation distance, measured as the absolute difference of its acceptance probabilities, if and only if there is no strictly increasing sequence of b+2 bins along which consecutive values of p_i - q_i have product strictly less than zero. Equal-mass bins may be skipped in a witness, and transitions of the rule at these bins still count. There is no change counted before the first or after the last bin.
-- source:
--   Finite exact-attainment exercise motivated by I. Diakonikolas, D. M. Kane and V. Nikishkin, Testing Identity of Structured Distributions, SODA 2015, https://doi.org/10.1137/1.9781611973730.123 (arXiv:1410.2266v1, section 2, interval partitions and A_k distance). That paper relates crossings and comparison on interval partitions and studies sample complexity. Here the distributions are specified exactly, and the Boolean rule has a fixed number of adjacent decision changes. For the experimental motivation see R. Ratcliff and J. N. Rouder, https://doi.org/10.1111/1467-9280.00067 .

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace EmulationTimeReadout
theorem full_gap_iff_no_long_alternation (n b : Nat) (p q : Fin (n + 1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpsum : (∑ i, p i) = 1) (hqsum : (∑ i, q i) = 1) :
    (∃ takeBin : Fin (n + 1) → Bool,
      (Finset.univ.filter (fun j : Fin n => takeBin j.castSucc ≠ takeBin j.succ)).card ≤ b ∧
      |∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => takeBin i = true), (p i - q i)| =
        (∑ i, |p i - q i|) / 2) ↔
    ¬ ∃ pick : Fin (b + 2) → Fin (n + 1), StrictMono pick ∧
      ∀ j : Fin (b + 1),
        (p (pick j.castSucc) - q (pick j.castSucc)) *
        (p (pick j.succ) - q (pick j.succ)) < 0 := by sorry
end EmulationTimeReadout
