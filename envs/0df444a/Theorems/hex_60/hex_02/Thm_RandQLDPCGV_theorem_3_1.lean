-- Prove2me | Theorems.hex_60.hex_02.Thm_RandQLDPCGV_theorem_3_1
-- name    : RandQLDPCGV.theorem_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:16.46949+00:00
-- url     : https://prove2.me/theorems/600214fe-beb0-56a3-9c1e-920353b2f191
-- title:
--   Theorem 3.1 — QLDPC rate-one ensemble with the pointwise bound (1)
-- statement:
--   Fix a prime $p$ and a rate $R\in(0,1)$. There is a function $\gamma_0(\varepsilon)>0$ such that for every $\gamma>0$ there are a check-weight bound $w$, a block size $m\ge1$, a threshold $n_0$ and $c>0$ with the following property. For every $n\ge n_0$ with $Rn\in\mathbb N$ there is a stabilizer code $L_{\rm out}\le\mathbb F_p^{2mn}$ ($[[n,Rn]]_{p^m}$) such that the Random-Model-1 ensemble $\{\Phi(L_{\rm out})\}_\Phi$ on $N=mn$ qudits satisfies:
--
--   1. every code of the ensemble has rate $R$ and checks of weight at most $w$;
--   2. for every $z\in\mathbb F_p^{2N}$,
--   $$\Pr_\Phi\big[z\in\Phi(L_{\rm out})^{\perp_{\rm sym}}\setminus\Phi(L_{\rm out})\big]\le p^{-N(1-R-\gamma)};\qquad(1)$$
--   3. for every $\varepsilon>0$ with $\gamma\le\gamma_0(\varepsilon)$, a random code has distance at least $(\delta_{\rm GV}(p,R)-\varepsilon)N$ with probability at least $1-e^{-cN}$.
--
--   The ensemble is QLDPC and is $\gamma$-close to a uniformly random stabilizer code in the sense of the pointwise bound (1).
--
--   Differences from the source:
--   - reading: "constants R, γ > 0" → R ∈ (0,1), γ > 0; reason: R is a rate
--   - reading: "for every large enough N" → N = mn for a block size m fixed by (p, R, γ) and every n ≥ n_0 with Rn ∈ ℕ; reason: the codes have blocklength mn (m is the outer alphabet exponent) and rate exactly R needs Rn ∈ ℕ; for irrational R no such n exists, as no code has irrational rate
--   - reading: z ∈ F_p^N → z ∈ F_p^{2N}; reason: z is a Pauli label of N qudits; F_p^N is a typo
--   - reading: "explicit stabilizer subspace L_out" → existence of L_out; reason: the paper defines no computational model and proves no running time; explicitness is not formalized
--   - reading: "checks of weight at most O_γ(1)"; "ε(γ)"; "1 − exp(−Ω_γ(N))" → ∃ w depending on (p, R, γ); ∃ γ_0(ε) > 0 with γ ≤ γ_0(ε); ∃ c > 0 depending on (p, R, γ); reason: standard reading of the asymptotic notation; ε(γ) → 0 as γ → 0 is the same as γ_0(ε) > 0 for every ε (cf. Lemma 3.5)
--   - encoding: Pr over the random model → uniform probability |{x ∈ S : E(x)}|/|S| over the finite sample space S of the model; reason: all the paper's random choices are uniform over finite sets
--   - encoding: distance d (a minimum, undefined when L^⊥ = L) → d ∈ ℕ∞ with d = ∞ when L^⊥ = L; "distance at least x" as: every v ∈ L^⊥ \ L has weight ≥ x; reason: Lean convention; same instances
-- source:
--   Mittal, Srivastava, Tulsiani, Wootters, Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound, arXiv:2610.02648v1, Theorem 3.1, p. 10 (PDF 12)

import Mathlib
import Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat

namespace RandQLDPCGV

/-- Theorem 3.1 (arXiv:2610.02648v1, p. 10): for a prime `p`, a rate `R ∈ (0,1)` and `γ > 0`, there
are a block size `m`, a check-weight bound `w` and, for every large `n` with `Rn ∈ ℕ`, an outer code
`L_out` such that the Random-Model-1 ensemble `{Φ(L_out)}_Φ` has blocklength `N = mn`, rate `R` and
checks of weight at most `w`, and `Pr_Φ[z ∈ Φ(L_out)^{⊥sym} \ Φ(L_out)] ≤ p^{−N(1−R−γ)}` for every
`z ∈ F_p^{2N}` (Eq. (1)); and for every `ε > 0`, once `γ ≤ γ₀(ε)`, a random code has distance at
least `(δ_GV(p,R) − ε) N` with probability at least `1 − exp(−c N)`, `c = c(γ) > 0`. -/
theorem theorem_3_1 {p : ℕ} [Fact p.Prime] (R : ℝ) (hR0 : 0 < R) (hR1 : R < 1) :
    ∃ γ₀ : ℝ → ℝ, (∀ ε > 0, 0 < γ₀ ε) ∧
    ∀ γ > 0, ∃ w m n₀ : ℕ, 1 ≤ m ∧ ∃ c > 0, ∀ n ≥ n₀, ∀ k : ℕ, (k : ℝ) = R * n →
      ∃ Lout : Submodule (ZMod p) (QV p (Fin n × Fin m)), IsStabCode Lout k ∧
        (∀ Φ ∈ model1Space p (Fin n) (Fin m), IsIsotropic (model1Code Lout Φ) ∧
          Module.finrank (ZMod p) (model1Code Lout Φ) + m * k = m * n ∧
          HasChecksOfWeight wt (model1Code Lout Φ) w) ∧
        (∀ z : QV p (Fin n × Fin m),
          unifProb (model1Space p (Fin n) (Fin m)) (fun Φ => z ∈ logicals (model1Code Lout Φ)) ≤
            (p : ℝ) ^ (-((m * n : ℕ) : ℝ) * (1 - R - γ))) ∧
        (∀ ε > 0, γ ≤ γ₀ ε →
          1 - Real.exp (-c * (m * n)) ≤ unifProb (model1Space p (Fin n) (Fin m))
            (fun Φ => DistAtLeast wt (model1Code Lout Φ) ((deltaGV p R - ε) * (m * n)))) := by sorry

end RandQLDPCGV
