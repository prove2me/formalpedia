-- Prove2me | Theorems.hex_81.hex_06.Thm_SmoothVDCP_lemma_4_14
-- name    : SmoothVDCP.lemma_4_14
-- status  : Proved
-- author  : @agupte
-- created : 2026-12-12T06:47:25.135644+00:00
-- url     : https://prove2.me/theorems/8106b875-0fa7-55b8-b095-bb6a5ff4c549
-- title:
--   Lemma 4.14 — correcting for the recovered part of the secret
-- statement:
--   Let $p$ be a prime, $H$ a finite abelian group, $s,t\in H$ and $A\le\widehat H$, and suppose $\chi_t$ extends $\chi_s|_A$: $a(t)=a(s)$ for every $a\in A$. Let $K=A^\perp=\{h\in H: a(h)=1\ \forall a\in A\}$ and $r=s-t$. Then:
--   1. $r\in K$;
--   2. for every label $f:\mathbb F_p\to\widehat H$ and $x\in\mathbb F_p$, multiplying the amplitude of $|x\rangle$ in $|\varphi^{f,s}_H\rangle$ by $\chi_t(f(x))^{-1}$ gives
--   $$\frac{\chi_s(f(x))}{\sqrt p}\,\chi_t(f(x))^{-1}=\frac{\chi_r(f(x))}{\sqrt p};$$
--   3. $\chi_r(a)$ depends only on the coset $a+A$, so the corrected state is the $p$-ary Fourier sample over $K$ with label $g(x)=f(x)+A$ (via $\widehat K\cong\widehat H/A$);
--   4. if $f$ is uniformly random among functions with $f(0)=0$, then $g$ is uniformly random among functions $\mathbb F_p\to\widehat H/A$ with $g(0)=0$.
--
--   This lets later stages work with the unknown part $r$ of the secret only.
--
--   **Formalization Note** Items 2–3 express "$|\varphi^{f,s}_H\rangle$ becomes $|\varphi^{g,r}_K\rangle$" at the level of amplitudes. The identification $\widehat K\cong\widehat H/A$ is made through the well-definedness in item 3, not stated as an isomorphism. Item 4 is an equality of distributions on functions $\mathbb F_p\to\widehat H/A$.
-- source:
--   A. Gupte, A Quasipolynomial Quantum Algorithm for the Vector Dihedral Coset Problem with Smooth Modulus, arXiv:2611.18857v1 (13 Nov 2026), https://arxiv.org/abs/2611.18857v1, §4.4, Lemma 4.14

import Mathlib
import Definitions.hex_91.hex_01.Def_SmoothVDCP_Algebra

namespace SmoothVDCP

open Classical in
/-- **Lemma 4.14 (character correction)**, arXiv:2611.18857v1, §4.4. Let `H` be a finite abelian
group, `s, t ∈ H`, `A ≤ Ĥ`, and suppose `χ_t` extends `χ_s|_A` (`a(t) = a(s)` for `a ∈ A`). Then
`r = s - t ∈ K = A^⊥`; multiplying the amplitude of `|x⟩` in `|φ^{f,s}_H⟩` by `χ_t(f(x))^{-1}`
gives the amplitude `χ_r(f(x))/√p`, which depends only on the coset `g(x) = f(x) + A`; and if `f`
is uniform among functions vanishing at `0`, so is `g`. -/
theorem lemma_4_14 (p : ℕ) [Fact p.Prime] (H : Type*) [AddCommGroup H] [Fintype H]
    (s t : H) (A : AddSubgroup (AddChar H ℂ)) (hext : ∀ a ∈ A, a t = a s) :
    s - t ∈ annihilator A ∧
      (∀ (f : ZMod p → AddChar H ℂ) (x : ZMod p),
        fourierAmp f s x * (f x t)⁻¹ = fourierAmp f (s - t) x) ∧
      (∀ a a' : AddChar H ℂ, a - a' ∈ A → a (s - t) = a' (s - t)) ∧
      PMF.map (fun f : Vanishing p (AddChar H ℂ) =>
          fun x => (QuotientAddGroup.mk (f.1 x) : AddChar H ℂ ⧸ A)) (PMF.uniformOfFintype _) =
        PMF.map (fun g : Vanishing p (AddChar H ℂ ⧸ A) => g.1) (PMF.uniformOfFintype _) := by sorry

end SmoothVDCP
