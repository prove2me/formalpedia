-- Prove2me | Theorems.hex_9f.hex_c1.Thm_StabExtentRank_lemma_A_2
-- name    : StabExtentRank.lemma_A_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:21.447476+00:00
-- url     : https://prove2.me/theorems/9fc10db9-9097-5ea7-a5cf-2238f8c5d258
-- title:
--   Lemma A.2 — a random Clifford basis
-- statement:
--   Let $G_0\le\bar{\mathcal P}_m$ be a fixed maximal commuting subgroup and $G$ uniformly random among the maximal commuting subgroups of $\bar{\mathcal P}_m$. Then
--   $$\mathbb E_G|G\cap G_0|=1+\frac{2^m-1}{2^m+1}<2.\tag{A.3}$$
--   Equivalently, for any fixed normalized stabilizer state $|s\rangle$ and a uniformly random Clifford $F$ modulo global phase,
--   $$\mathbb E_F|G_{Fs}\cap Z_m|=\frac{2^{m+1}}{2^m+1}.$$
--   For $m=0$ (with $\mathcal H_0=\mathbb C$ and $\bar{\mathcal P}_0=\{e\}$) both expectations equal one.
--
--   A random Clifford therefore makes a stabilizer state nearly full-support on average.
--
--   Differences from the source:
--   - encoding: uniformly random G and uniformly random Clifford F modulo global phase → finite averages over the set of maximal commuting subgroups and over the phase classes of Clifford unitaries; reason: the uniform distribution on a finite set
--   - encoding: for m = 0 both expectations equal one → covered by the general formulas at m = 0; reason: 1 + 0/2 = 1 and 2/2 = 1
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Lemma A.2, p. 29

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_29.hex_ae.Def_StabExtentRank_NormalForm

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Lemma A.2 (A random Clifford basis; arXiv:2610.06819v1, p. 29). For a fixed maximal commuting
subgroup `G₀ ≤ P̄_m` and `G` uniformly random among the maximal commuting subgroups of `P̄_m`,
`E_G |G ∩ G₀| = 1 + (2^m - 1)/(2^m + 1) < 2` (eq. (A.3)). Equivalently, for any fixed normalized
stabilizer state `s` and a uniformly random Clifford `F` modulo global phase,
`E_F |G_{Fs} ∩ Z_m| = 2^{m+1}/(2^m + 1)`. Every `m ≥ 0` is included (both averages are `1` at
`m = 0`). -/
theorem lemma_A_2 (m : ℕ) :
    (∀ G₀ : AddSubgroup (PBar m), IsMaxCommuting G₀ →
      avgMaxComm (fun G => (((G ⊓ G₀ : AddSubgroup (PBar m)) : Set (PBar m)).ncard : ℝ)) =
        1 + ((2 : ℝ) ^ m - 1) / ((2 : ℝ) ^ m + 1) ∧
      1 + ((2 : ℝ) ^ m - 1) / ((2 : ℝ) ^ m + 1) < 2) ∧
    (∀ s : QState m, IsStabilizerState s →
      avgCliffModPhase (fun F => ((pfStabGroup (F *ᵥ s) ∩ zClasses m).ncard : ℝ)) =
        (2 : ℝ) ^ (m + 1) / ((2 : ℝ) ^ m + 1)) := by sorry

end StabExtentRank
