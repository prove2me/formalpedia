-- Prove2me | Theorems.hex_d1.hex_40.Thm_BoundedRandDistortion_lemma_4_4_two_step_path
-- name    : BoundedRandDistortion.lemma_4_4_two_step_path
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:42.512093+00:00
-- url     : https://prove2.me/theorems/d140e47a-2568-5522-802d-f40e7dc4840f
-- title:
--   Lemma 4.4 — a two-step path $j^*\to k\to i^*$ with weights $\theta$ and $\frac12-\theta$
-- statement:
--   In any election, for every Maximal Lottery $D_{ML}$, every $j^*\in\mathrm{Supp}(D_{ML})$, every candidate $i^*$ and every $\theta\in(0,\frac12)$, there is a candidate $k$ with $s_{j^*\succ k}\ge\theta$ and $s_{k\succ i^*}\ge\frac12-\theta$.
--
--   Differences from the source:
--   - generalization: i* is the candidate of minimum social cost → every candidate i*; reason: the proof uses only s_{D_ML ≻ i*} ≥ 1/2 (Theorem 2.12), valid for every candidate; it specialises to the SC-minimiser
--   - reading: s_{i≻D}, s_{D≻D′} literally average the indicator 1[i ≻_v j], which is 0 for i = j → lottery fractions average s_{i≻j} with the stipulated s_{j≻j} = 1/2 (sCandLot, sLotCand, sLot); reason: the paper stipulates s_{j≻j} = 1/2 (PDF 7) and uses it inside lottery fractions (s_{D≻D} = 1/2, PDF 28; proof of Fact 4.3, PDF 21; value 1/2 of the constant-sum Condorcet game)
-- source:
--   arXiv:2602.08871v2, Lemma 4.4, p. 20 (PDF 22)

import Definitions.hex_c5.hex_62.Def_BoundedRandDistortion_IsMaximalLottery

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Lemma 4.4 (PDF p. 22), for every candidate `i*`. For a Maximal Lottery `D_ML`,
`j* ∈ Supp(D_ML)` and `θ ∈ (0, 1/2)`, there is a candidate `k` with `s_{j*≻k} ≥ θ` and
`s_{k≻i*} ≥ 1/2 − θ`. -/
theorem lemma_4_4_two_step_path {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (D : C → ℝ) (hD : IsMaximalLottery E D) (jstar : C) (hj : 0 < D jstar)
    (istar : C) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    ∃ k : C, θ ≤ sPair E jstar k ∧ 1 / 2 - θ ≤ sPair E k istar := by sorry

end BoundedRandDistortion
