-- Prove2me | Theorems.hex_87.hex_d9.Thm_HiddenCodeSampling_corollary_D_3
-- name    : HiddenCodeSampling.corollary_D_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:52.521247+00:00
-- url     : https://prove2.me/theorems/87d978e6-4fdb-5fcf-afb7-ad903d6cb3f5
-- title:
--   Corollary D.3 — given a $q$-query transcript, one decoder answer is near-uniform
-- statement:
--   Fix $k\ge1$ and write $n=k+m$, $N=2^n$, $r=2^k$. There is a constant $C$ depending only on $k$ such that for every $m\ge1$, every invertible $T_X$, every maximum-likelihood decoder rule $D$, every transcript $\mathcal T$ that queried a set $Q$ of at most $q$ points of the uniformly random $f$ and received the answers $a|_Q$, every syndrome $s$ and every logical label $\ell$ (which may be chosen using $\mathcal T$),
--
--   $$
--   \Big|\Pr[D(s)=\ell\mid\mathcal T]-\frac1r\Big|\ \le\ C\,\frac{q+1}{\sqrt N}. \qquad (101)
--   $$
--
--   This gives the first moment $\mathbb E[P\mid\mathcal T]=1/r+O_k((q+1)/\sqrt N)$ of the PeakVerification fraction in the proof of Theorem 6.1.
--
--   Differences from the source:
--   - encoding: $n$ physical qubits with $n>k$ → $n=k+m$ with $m\ge 1$; raw strings `Fin (k+m) → ZMod 2`, $T_X\in GL_{k+m}(\mathbb F_2)$, $\ell$ = first $k$ and $s$ = last $m$ bits of $T_Xx$; reason: the same instances: every $n>k$ is $k+m$ with $m\ge1$, and $C_X=T_X^{-1}(\mathbb F_2^k\times 0)$ is determined by $T_X$
--   - encoding: $f:\mathbb F_2^n\to\{+1,-1\}$ → $f$ valued in the unit group $\mathbb Z^\times=\{1,-1\}$; reason: the same functions
--   - reading: conditioning on Bob's coins and transcript $\mathcal T$ → conditioning the uniform $f$ on its values on the queried set $Q$ ($|Q|\le q$); reason: as in Lemma D.2 (p. 42)
--   - reading: $=\frac1r+O_k\big(\frac{q+1}{\sqrt N}\big)$ → $|\Pr-\frac1r|\le C\frac{q+1}{\sqrt N}$ with $C$ depending only on $k$; reason: the paper's $O_k$ convention; two-sided
--   - generalization: the decoder $D(s)=\arg\max_\ell p_f(T_X^{-1}(\ell,s))$ with a fixed tie rule → every decoder rule that picks a maximizer for every oracle and syndrome; reason: it holds for each tie rule, in particular the fixed one
--   - generalization: Alice's private $T_X$ (Bob does not know it) → the bound holds for every fixed invertible $T_X$, and the prover is quantified after $T_X$, so it may depend on it; reason: a prover that ignores $T_X$ is one instance
-- source:
--   Deshpande, Fefferman, Ghosh, Gullans, Hangleiter, Efficiently verifiable quantum advantage using error correction, arXiv:2510.05262v2, Appendix D.2, p. 43 (PDF 43), Corollary D.3, Eq. (101)

import Mathlib
import Definitions.hex_50.hex_c3.Def_HiddenCodeSampling_FourierFishing

namespace HiddenCodeSampling

/-- **Corollary D.3** (arXiv:2510.05262v2, Appendix D.2, p. 43). Fix `k ≥ 1`. There is a constant
`C` (depending only on `k`) such that for every `m ≥ 1` (`n = k + m`, `N = 2ⁿ`, `r = 2^k`), every
invertible `T_X`, every maximum-likelihood decoder rule, every transcript that queried a set `Q` of at
most `q` points and received the answers `a|_Q`, every syndrome `s` and every logical label `ℓ`
(possibly chosen using the transcript), `|Pr[D(s) = ℓ | T] − 1/r| ≤ C (q + 1)/√N` (101). -/
theorem corollary_D_3 (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
      ∀ (T : GL (Fin (k + m)) (ZMod 2)) (Dec : BoolOracle k m → (Fin m → ZMod 2) → Fin k → ZMod 2),
        IsMLDecoderRule T Dec →
        ∀ (q : ℕ) (Q : Finset (RawVec k m)) (a : BoolOracle k m), Q.card ≤ q →
          ∀ (s : Fin m → ZMod 2) (ℓ : Fin k → ZMod 2),
            |condAvg Q a (fun f => ind (Dec f s = ℓ)) - 1 / (2 : ℝ) ^ k|
              ≤ C * ((q : ℝ) + 1) / Real.sqrt ((2 : ℝ) ^ (k + m)) := by sorry

end HiddenCodeSampling
