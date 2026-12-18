-- Prove2me | Theorems.hex_4b.hex_9f.Thm_RandQLDPCGV_corollary_3_9
-- name    : RandQLDPCGV.corollary_3_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:52.432362+00:00
-- url     : https://prove2.me/theorems/4b9f2b08-0ac4-5145-9d76-45a083a1a873
-- title:
--   Corollary 3.9 — hashing bound for randomly concatenated codes
-- statement:
--   Let $\nu$ be a probability distribution on $\mathbb F_p^2$ (the single-qudit Pauli errors) and $\varepsilon>0$. There are $\gamma>0$ (the parameter of the rate-one ensemble), $c>0$ and $N_0$ such that for every $N=mn\ge N_0$, every rate
--   $$0<R\le1-\frac{H_2(\nu)}{\log_2p}-\varepsilon$$
--   with $Rn\in\mathbb N$, and every $[[n,Rn]]_{p^m}$ outer code $L_{\rm out}$ whose Random-Model-1 ensemble satisfies the pointwise bound (1) with this $\gamma$, a random code $\Phi(L_{\rm out})$ has decoding error at most $e^{-cN}$ on the memoryless Pauli channel $\nu$, with probability at least $1-e^{-cN}$.
--
--   The rate-one ensemble thus achieves the hashing bound up to $\varepsilon$.
--
--   Differences from the source:
--   - generalization: "a random code in the rate-one ensemble" (Theorem 3.1's ensemble) → every Random-Model-1 ensemble of rate R satisfying Eq. (1) with γ = γ(ν, ε); reason: the proof uses only Eq. (1); Theorem 3.1 provides such an ensemble for every γ, so the statement specializes to the printed one
--   - reading: "decoding error exp(−Ω(N)) with probability 1 − exp(−Ω(N))" → ∃ c > 0, N_0: decoding error ≤ e^{−cN} with probability ≥ 1 − e^{−cN} for N ≥ N_0; reason: standard reading
--   - reading: R ≤ 1 − H_2(ν)/log_2 p − ε → 0 < R ≤ 1 − H_2(ν)/log_2 p − ε; reason: R is a rate
--   - encoding: decoding error of the code → least failure probability over syndrome decoders, failure iff e − D(syn e) ∉ L; reason: the paper's typical-set decoder is one syndrome decoder
--   - encoding: Pr over the random model → uniform probability |{x ∈ S : E(x)}|/|S| over the finite sample space S of the model; reason: all the paper's random choices are uniform over finite sets
-- source:
--   Mittal, Srivastava, Tulsiani, Wootters, Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound, arXiv:2610.02648v1, Corollary 3.9, p. 13 (PDF 15)

import Mathlib
import Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat
import Definitions.hex_23.hex_8e.Def_RandQLDPCGV_Channels

namespace RandQLDPCGV

/-- Corollary 3.9 (arXiv:2610.02648v1, p. 13), for every Random-Model-1 ensemble satisfying the
pointwise bound Eq. (1): for a single-qudit Pauli error distribution `ν` and `ε > 0` there is a
`γ > 0` (the parameter of the rate-one ensemble) and `c > 0` such that for every rate
`R ≤ 1 − H_2(ν)/log_2 p − ε` and every large `N = mn`, if the ensemble `{Φ(L_out)}_Φ` of rate `R`
satisfies Eq. (1) with this `γ`, then with probability at least `1 − exp(−cN)` a random code has
decoding error at most `exp(−cN)` on the memoryless Pauli channel `ν`. -/
theorem corollary_3_9 {p : ℕ} [Fact p.Prime] (ν : ZMod p × ZMod p → ℝ) (hν : IsDist ν)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ γ > 0, ∃ c > 0, ∃ N₀ : ℕ, ∀ n m : ℕ, N₀ ≤ m * n →
      ∀ R : ℝ, 0 < R → R ≤ 1 - H2 ν / Real.logb 2 p - ε →
      ∀ k : ℕ, (k : ℝ) = R * n →
      ∀ Lout : Submodule (ZMod p) (QV p (Fin n × Fin m)), IsStabCode Lout k →
      (∀ z : QV p (Fin n × Fin m),
        unifProb (model1Space p (Fin n) (Fin m)) (fun Φ => z ∈ logicals (model1Code Lout Φ)) ≤
          (p : ℝ) ^ (-((m * n : ℕ) : ℝ) * (1 - R - γ))) →
      1 - Real.exp (-c * (m * n)) ≤ unifProb (model1Space p (Fin n) (Fin m))
        (fun Φ => pauliFailProb (model1Code Lout Φ) ν ≤ Real.exp (-c * (m * n))) := by sorry

end RandQLDPCGV
