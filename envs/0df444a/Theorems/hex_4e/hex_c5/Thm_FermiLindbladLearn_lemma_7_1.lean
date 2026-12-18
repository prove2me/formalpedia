-- Prove2me | Theorems.hex_4e.hex_c5.Thm_FermiLindbladLearn_lemma_7_1
-- name    : FermiLindbladLearn.lemma_7_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:09.143612+00:00
-- url     : https://prove2.me/theorems/4ec58537-7c02-5808-97c8-abff8f02f4a9
-- title:
--   Lemma 7.1 — signed inversion with local coefficient control: (79), norms $\le2^k$, $\|\hat x-x\|_{\mathrm{loc},1}\le9\cdot4^kd\nu+2\cdot4^kb$
-- statement:
--   (i) The inverse of the signed map $T$ on $\mathcal I^\chi_k$ is $\chi_{A,B}=\sum_{E\subseteq\mathcal M(R^c),|R\cup\mathrm{supp}_f(E)|\le k}(-1)^{|\mathrm{supp}_f(E)|}s_R(A,B;E)y_{A\sqcup E,B\sqcup E}$ (79). (ii) Both $T$ and $T^{-1}$ have induced local coefficient one-norm at most $2^k$. (iii) There is $C_k$ such that, for $\mathcal L\in\mathbb L_k$ with coefficients $x=(h,G)$ satisfying (78), every $\nu>0$ and every $\hat y$ with $\|\hat y-y\|_\infty\le\nu$ ($y=T\chi$), setting $\tilde y_{A,B}=\hat y_{A,B}1\{|\hat y_{A,B}|>2\nu\}$ (80) and extracting $\hat x$ from $T^{-1}\tilde y$ by (19)–(20), $\|\hat x-x\|_{\mathrm{loc},1}\le9\cdot4^kd\nu+2\cdot4^kb$ (81) and $\deg(\hat x)\le C_k(d+b/\nu)$; taking the real part of $\hat h$ and the Hermitian part of $\hat G$ preserves the error bound and changes this degree bound by at most a constant factor.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - reading: changes this degree bound by at most a constant factor → the factor $2$: $\deg\le2C_k(d+b/\nu)$; reason: the proof's factor (real and Hermitian parts at most double the nonzero entries per mode); brief's declared reading
--   - encoding: the inverse of $T$ on $\mathcal I^\chi_k$ → the two identities $T^{-1}T=\mathrm{id}$ and $TT^{-1}=\mathrm{id}$ evaluated at every index of $\mathcal I^\chi_k$; reason: both maps only read entries of $\mathcal I^\chi_k$ there
--   - encoding: supplied degree $d$ → $d\in\mathbb N$; reason: a coefficient degree is an integer; a real bound $d$ is equivalent to $\lfloor d\rfloor$ for the hypothesis and gives a weaker conclusion
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Lemma 7.1, p. 25

import Mathlib
import Definitions.hex_9e.hex_26.Def_FermiLindbladLearn_Recovery

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

/-- Lemma 7.1 (Signed inversion with local coefficient control), arXiv:2610.00448v1, p. 25.
(i) The inverse of `T` on `𝓘^χ_k` is
`χ_{A,B} = Σ_{E ⊆ ℳ(Rᶜ), |R ∪ supp_f(E)| ≤ k} (−1)^{|supp_f(E)|} s_R(A,B;E) y_{A⊔E,B⊔E}` (79).
(ii) Both `T` and `T^{−1}` have induced local coefficient one-norm at most `2^k`.
(iii) There is `C_k` such that for `L ∈ L_k` with coefficients `x = (h, G)` satisfying (78)
(`deg(x^{big}) ≤ d`, `‖x − x^{big}‖_{loc,1} ≤ b`), every `ν > 0` and every `ŷ` with
`‖ŷ − y‖_∞ ≤ ν` (`y = Tχ`), the thresholded `ỹ_{A,B} = ŷ_{A,B} 1{|ŷ_{A,B}| > 2ν}` (80) and
`x̂` extracted from `T^{−1}ỹ` by (19)–(20) satisfy `‖x̂ − x‖_{loc,1} ≤ 9·4^k dν + 2·4^k b` (81) and
`deg(x̂) ≤ C_k(d + b/ν)`; taking the real part of `ĥ` and the Hermitian part of `Ĝ` preserves the
error bound and changes this degree bound by at most the factor `2`. -/
theorem lemma_7_1 (k : ℕ) (hk : 1 ≤ k) :
    (∀ {m : ℕ} (y : Lab m → Lab m → ℂ), ∀ p ∈ chiIdx m k,
      Tinv k (Tmap k y) p.1 p.2 = y p.1 p.2 ∧ Tmap k (Tinv k y) p.1 p.2 = y p.1 p.2) ∧
    (∀ {m : ℕ} (z : Lab m → Lab m → ℂ),
      locNormChi k (Tmap k z) ≤ 2 ^ k * locNormChi k z ∧
      locNormChi k (Tinv k z) ≤ 2 ^ k * locNormChi k z) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (D : Decomp m), IsWitness k D →
      ∀ (d : ℕ) (b ν : ℝ) (xbig : CoeffArray m) (yh : Lab m → Lab m → ℂ),
        cdeg k xbig ≤ d → locNorm k (coeffs (gen D) - xbig) ≤ b → 0 < ν →
        (∀ p ∈ chiIdx m k, ‖yh p.1 p.2 - Tmap k (chi (gen D)) p.1 p.2‖ ≤ ν) →
        locNorm k (thrInvert k ν yh - coeffs (gen D)) ≤ 9 * 4 ^ k * d * ν + 2 * 4 ^ k * b ∧
        (cdeg k (thrInvert k ν yh) : ℝ) ≤ C * (d + b / ν) ∧
        locNorm k (realHerm (thrInvert k ν yh) - coeffs (gen D)) ≤
          9 * 4 ^ k * d * ν + 2 * 4 ^ k * b ∧
        (cdeg k (realHerm (thrInvert k ν yh)) : ℝ) ≤ 2 * C * (d + b / ν) := by sorry

end FermiLindbladLearn
