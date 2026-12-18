-- Prove2me | Theorems.hex_6a.hex_23.Thm_RandQLDPCGV_lemma_3_3
-- name    : RandQLDPCGV.lemma_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:08.7926+00:00
-- url     : https://prove2.me/theorems/6a23b883-2b9f-565f-9cab-764165fc5c02
-- title:
--   Lemma 3.3 — weight bounds via the outer code
-- statement:
--   Let $L\le\mathbb F_p^{2mn}$ define an $[[n,k,d]]_q$ stabilizer code, $q=p^m$, and fix an integer $1\le d_0\le d$. Then for every set $S\subseteq[n]$,
--   $$A_S\big(L^{\perp_{\rm sym}}\setminus L\big)\le(p^{2m})^{|S|-d_0+1}\cdot A_{<d_0}(L).$$
--
--   The number of nontrivial logicals with a given support is controlled by the number of low-weight stabilizers, which motivates the notion of $\eta$-degeneracy.
--
--   **Formalization Note** The exponent $|S|-d_0+1$ may be $\le0$; the power is an integer power in $\mathbb R$. $d$ may be $\infty$.
--
--   Differences from the source:
--   - reading: S ⊂ [n] → every S ⊆ [n] (S = [n] allowed); reason: the proof never uses properness
--   - encoding: counts A_S, A_{<d_0} as sets → their cardinalities; exponent in ℤ; reason: Lean convention; same instances
-- source:
--   Mittal, Srivastava, Tulsiani, Wootters, Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound, arXiv:2610.02648v1, Lemma 3.3, p. 10 (PDF 12)

import Mathlib
import Definitions.hex_52.hex_ea.Def_RandQLDPCGV_Symplectic

namespace RandQLDPCGV

/-- Lemma 3.3 (arXiv:2610.02648v1, p. 10): for an `[[n, k, d]]_q` stabilizer code `L ⩽ F_p^{2mn}`
and an integer `1 ≤ d₀ ≤ d`, every `S ⊆ [n]` has
`A_S(L^{⊥sym} \ L) ≤ (p^{2m})^{|S| − d₀ + 1} · A_{<d₀}(L)`. -/
theorem lemma_3_3 {p : ℕ} [Fact p.Prime] {n m k : ℕ}
    (L : Submodule (ZMod p) (QV p (Fin n × Fin m))) (hL : IsStabCode L k)
    (d₀ : ℕ) (hd₀ : 1 ≤ d₀) (hd₀d : (d₀ : ℕ∞) ≤ codeDist wtBlk L) (S : Finset (Fin n)) :
    (countSupp (logicals L) S : ℝ) ≤
      ((p : ℝ) ^ (2 * m)) ^ ((S.card : ℤ) - d₀ + 1) * (countLt (L : Set (QV p (Fin n × Fin m))) d₀ : ℝ) := by sorry

end RandQLDPCGV
