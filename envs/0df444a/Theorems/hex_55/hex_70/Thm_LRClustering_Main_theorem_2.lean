-- Prove2me | Theorems.hex_55.hex_70.Thm_LRClustering_Main_theorem_2
-- name    : LRClustering.Main.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T03:28:10.807923+00:00
-- url     : https://prove2.me/theorems/55708e1e-8bed-517f-9b4a-8bbf2e4bd351
-- title:
--   Theorem 2 — exponential clustering: a spectral gap implies $|\langle\Omega,A\tau_{ib}(B)\Omega\rangle|\le c(A,B)e^{-\mu d(x,Y)(1+\gamma^2b^2/(4\mu^2d(x,Y)^2))}$
-- statement:
--   Let $(V,d)$ be a finite metric space. Each vertex carries a finite-dimensional Hilbert space of dimension at most $N$. Let $\Phi$ be an interaction with Hamiltonian $H_V=\sum_X\Phi(X)$ and dynamics $\tau_t$, and fix $\lambda>0$. Let $\pi$ be a $*$-representation of $\mathcal A_V$ on a complex Hilbert space $\mathcal K$. Let $H\ge0$ be a self-adjoint, possibly unbounded, operator on $\mathcal K$ with $\pi(\tau_t(A))=e^{itH}\pi(A)e^{-itH}$ for all $t$ and $A$. Let $\Omega\in\mathcal K$ be a unit vector with $H\Omega=0$, let $\gamma>0$ satisfy $\mathrm{spec}(H)\cap(0,\gamma)=\emptyset$, and let $P_0$ be the projection onto $\ker H$. Put
--   $$\mu=\frac{\gamma\lambda}{4\|\Phi\|_\lambda+\gamma}.\qquad(12)$$
--   Then for every $x\in V$, every nonempty $Y\subseteq V$ with $x\notin Y$, every $A\in\mathcal A_x$ and $B\in\mathcal A_Y$ with $P_0B\Omega=P_0B^*\Omega=0$, and every real $b$ with $0\le\gamma b\le2\mu d(x,Y)$,
--   $$|\langle\Omega,A\tau_{ib}(B)\Omega\rangle|\le c(A,B)\,e^{-\mu d(x,Y)\left(1+\frac{\gamma^2b^2}{4\mu^2d(x,Y)^2}\right)},\qquad(10)$$
--   $$c(A,B)=\|A\|\|B\|\Big(1+\frac{2|Y|}{\pi}+\frac1{\sqrt{\pi\mu d(x,Y)}}\Big).\qquad(11)$$
--   Here $\langle\Omega,A\tau_{ib}(B)\Omega\rangle=\langle\pi(A)^*\Omega,e^{-bH}\pi(B)\Omega\rangle$. A spectral gap above the ground state therefore forces exponential decay of ground-state correlations in the distance $d(x,Y)$.
--
--   Differences from the source:
--   - reading: Sec. 2 also allows an infinite vertex set (a net of finite systems, the quasi-local algebra $\mathcal A$, dynamics cited from [15]) → $V$ is an arbitrary finite metric space and $\mathcal A=\mathcal A_V$; reason: the paper defines $\tau_t$ only for finite $V$ (p. 2) and both proofs differentiate $e^{itH}Ae^{-itH}$ (Eq. (15)); the bounds do not depend on $|V|$
--   - reading: "There exists $\mu>0$ … and $b$ sufficiently small, there is a constant $c(A,B)$", followed by "One can take" (11), (12) and "The bound is valid for $0\le\gamma b\le2\mu d(x,Y)$" → the bound (10) with exactly $\mu=\gamma\lambda/(4\|\Phi\|_\lambda+\gamma)$, $c(A,B)$ of (11), for every $b$ with $0\le\gamma b\le2\mu d(x,Y)$; reason: the paper itself fixes $\mu$, $c(A,B)$ and the range of $b$; the explicit form is what the proof establishes (Eqs. (47)-(49)) and implies the existential wording
--   - generalization: the spectral gap $\gamma=\sup\{\delta>0:\mathrm{spec}(H)\cap(0,\delta)=\emptyset\}$ → any real $\gamma>0$ with $\mathrm{spec}(H)\cap(0,\gamma)=\emptyset$ (`P (Set.Ioo 0 γ) = 0`); reason: the paper's $\gamma$, when finite, satisfies the hypothesis because $(0,\gamma)=\bigcup_{\delta<\gamma}(0,\delta)$, so the statement specializes to the paper's; it also avoids $\gamma=+\infty$ when $\mathrm{spec}(H)\subseteq\{0\}$, where (12) is undefined; the proof uses only $\mathrm{spec}(H)\cap(0,\gamma)=\emptyset$
--   - generalization: a representation $\pi:\mathcal A\to\mathcal B(\mathcal H)$ → any $*$-homomorphism `Obs n →⋆ₙₐ[ℂ] (K →L[ℂ] K)`, not required to be unital; reason: unital representations are a special case; the proof uses only that $\pi$ is a $*$-homomorphism
--   - encoding: a self-adjoint, possibly unbounded, $H$ on $\mathcal H$ with $H\ge0$, $H\Omega=0$, $\mathrm{spec}(H)\cap(0,\gamma)=\emptyset$, $P_0$ the projection onto $\ker H$, and $e^{itH}$ → a projection-valued measure $P$ on $\mathcal K$ with $P((-\infty,0))=0$, $P(\{0\})\Omega=\Omega$, $P((0,\gamma))=0$, $P_0=P(\{0\})$, and $e^{itH}$, $e^{-bH}$ as bounded spectral integrals; reason: spectral theorem: self-adjoint operators correspond bijectively to projection-valued measures on $\mathbb R$, and each condition is equivalent to its translation ($\mathrm{spec}(H)=\operatorname{supp}P$; $(0,\gamma)$ is open)
--   - encoding: $\langle\Omega,A\tau_{ib}(B)\Omega\rangle$ (Eq. (9)) → $\langle\pi(A)^*\Omega,e^{-bH}\pi(B)\Omega\rangle$ (`correlation`); reason: $\tau_{ib}(B)=e^{-bH}Be^{bH}$ is in general unbounded; since $e^{bH}\Omega=\Omega$ the two expressions agree
--   - encoding: $\Omega$ a vector state; $A$ for $\pi(A)$ and $B^*$ for $\pi(B)^*$; $\|A\|$, $\|B\|$ in (11) → $\|\Omega\|=1$; $\pi(A)$, $\pi(B)$, $\pi(B^*)=\pi(B)^*$ written out; $\|A\|$, $\|B\|$ the norms in $\mathcal A_V$; reason: a vector state is a unit vector; $\mathcal A_V$ is a full matrix algebra, so a nonzero $*$-homomorphism is injective and isometric, $\|\pi(A)\|=\|A\|$, and for $\pi=0$ both sides of (10) are trivial
--   - encoding: a finite-dimensional Hilbert space $\mathcal H_x$ at each vertex with $\dim\mathcal H_x\le N$ → $\mathcal H_x=\mathbb C^{n(x)}$ with $n(x)\le N$, $N\in\mathbb N$; $\mathcal A_V$ = matrices over the product basis with the operator norm; reason: every finite-dimensional Hilbert space is unitarily equivalent to $\mathbb C^{\dim}$; commutators and operator norms are invariant
--   - reading: $\mathcal H_X=\bigotimes_{x\in V}\mathcal H_x$ (printed), $\mathcal A_X=\mathcal B(\mathcal H_X)\subset\mathcal A_V$ → $\mathcal A_X$ = operators $m\otimes 1_{V\setminus X}$ with $m$ acting on $\bigotimes_{x\in X}\mathcal H_x$ (`SupportedOn X`); reason: the printed index $V$ is a typo: $\mathcal H_X$ must depend on $X$, and the paper embeds $\mathcal A_X$ in $\mathcal A_V$ as $A\otimes 1$
--   - encoding: $\Phi\in\mathcal B_\lambda$ ($\|\Phi\|_\lambda<\infty$) → any interaction $\Phi$ (no finiteness hypothesis); reason: for finite $V$ the supremum in (1) is a maximum of finitely many finite numbers (p. 2), so every interaction is in $\mathcal B_\lambda$
--   - encoding: $Y\subset V$ with $d(x,Y)$ → `Y : Finset V` with `Y.Nonempty`; $d(x,Y)=\min_{y\in Y}d(x,y)$; reason: nondegeneracy: $d(x,\emptyset)$ is undefined; for $Y=\emptyset$ an element of $\mathcal A_\emptyset$ is a scalar
-- source:
--   Nachtergaele, Sims, Lieb-Robinson Bounds and the Exponential Clustering Theorem, arXiv:math-ph/0506030v3, Theorem 2, p. 4, Eqs. (10)-(12)

import Mathlib
import Definitions.hex_28.hex_9a.Def_LRClustering_Main_Setting
import Definitions.hex_9d.hex_bc.Def_LRClustering_Main_Representation

set_option autoImplicit false
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace LRClustering.Main

open TeschlQM.Shared

/-- Theorem 2 (Exponential Clustering), arXiv:math-ph/0506030v3, p. 4, Eqs. (10)-(12). Finite
system on a finite metric space with site dimensions `n x ≤ N`, interaction `Φ`, `λ > 0`; a
`*`-representation `π` of `A_V` on a Hilbert space `K` and a self-adjoint `H ≥ 0` on `K` (given
by its projection-valued measure `P`) with `π(τ_t(A)) = e^{itH} π(A) e^{−itH}`; a unit vector `Ω`
with `HΩ = 0`; a gap `γ > 0` with `spec(H) ∩ (0, γ) = ∅`. With `µ = γλ/(4‖Φ‖_λ + γ)` (12), for
`x ∉ Y` (`Y` nonempty), `A ∈ A_x`, `B ∈ A_Y` with `P_0 B Ω = P_0 B* Ω = 0` and `0 ≤ γb ≤ 2µd(x,Y)`:
`|⟨Ω, A τ_{ib}(B) Ω⟩| ≤ c(A,B) e^{−µ d(x,Y) (1 + γ²b²/(4µ²d(x,Y)²))}` (10), with
`c(A,B) = ‖A‖ ‖B‖ (1 + 2|Y|/π + 1/√(πµ d(x,Y)))` (11). -/
theorem theorem_2 {V : Type*} [Fintype V] [DecidableEq V] [MetricSpace V]
    (n : V → ℕ) (N : ℕ) (hN : ∀ x, n x ≤ N)
    (Φ : Finset V → Obs n) (hΦ : IsInteraction Φ) (lam : ℝ) (hlam : 0 < lam)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : Obs n →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (P : Set ℝ → (K →L[ℂ] K))
    (hP : IsProjValuedMeasure P) (hdyn : Implements Φ π P)
    (hHpos : P (Set.Iio 0) = 0)
    (Ω : K) (hΩnorm : ‖Ω‖ = 1) (hΩground : P {0} Ω = Ω)
    (γ : ℝ) (hγ : 0 < γ) (hgap : P (Set.Ioo 0 γ) = 0)
    (x : V) (Y : Finset V) (hY : Y.Nonempty) (hxY : x ∉ Y)
    (A B : Obs n) (hA : SupportedOn {x} A) (hB : SupportedOn Y B)
    (hPB : groundProj P (π B Ω) = 0) (hPBstar : groundProj P (π (star B) Ω) = 0)
    (b : ℝ) (hb0 : 0 ≤ γ * b)
    (hb1 : γ * b ≤ 2 * (γ * lam / (4 * lamNorm N lam Φ + γ)) * setDist x Y) :
    ‖correlation π P Ω A B b‖ ≤
      ‖A‖ * ‖B‖ *
          (1 + 2 * (Y.card : ℝ) / Real.pi +
            1 / Real.sqrt (Real.pi * (γ * lam / (4 * lamNorm N lam Φ + γ)) * setDist x Y)) *
        Real.exp (-((γ * lam / (4 * lamNorm N lam Φ + γ)) * setDist x Y) *
          (1 + γ ^ 2 * b ^ 2 /
            (4 * (γ * lam / (4 * lamNorm N lam Φ + γ)) ^ 2 * setDist x Y ^ 2))) := by sorry

end LRClustering.Main
