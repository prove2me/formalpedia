-- Prove2me | Theorems.hex_cd.hex_37.Thm_RamanujanPetersson_EtOrth_lpsi_count_affineLine_tensor_free
-- name    : RamanujanPetersson.EtOrth.lpsi_count_affineLine_tensor_free
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T18:25:32.544971+00:00
-- url     : https://prove2.me/theorems/cd37d60a-b0ce-5504-80c1-0bb9862babd4
-- title:
--   Artin-Schreier sheaves on the affine line: $H^0_c(\mathbb{A}^1, \mathcal{L}_\psi(f) \otimes M) = 0$ and $H^1_c(\mathbb{A}^1, \mathcal{L}_\psi(f) \otimes M)$ is free of rank $r(\deg f - 1)$
-- statement:
--   Let $\mathbb{F}_q$ be a finite field, $K$ an algebraically closed field that is algebraic over $\mathbb{F}_q$ (so $K$ is an algebraic closure of $\mathbb{F}_q$; let $p$ be its characteristic), $\ell$ a prime with $\ell \ne 0$ in $K$, and $\Lambda$ a finite local ring whose maximal ideal is principal, $\mathfrak{m}_\Lambda = (\lambda)$, with $\ell^m = 0$ in $\Lambda$ for some $m$. Let $\psi\colon (\mathbb{F}_q, +) \to (\Lambda, \cdot)$ be an additive character such that $\psi(a) - 1$ is a unit of $\Lambda$ for some $a \in \mathbb{F}_q$. Let $f \in K[T]$ be a polynomial of degree $N \ge 1$ with $p \nmid N$, and let $M$ be a free $\Lambda$-module of rank $r$.
--
--   Let $\mathbb{A}^1_K = \operatorname{Spec} K[T]$ and let $\mathcal{L}_\psi(f)$ be the Artin-Schreier sheaf of $\Lambda$-modules on $\mathbb{A}^1_K$ attached to $f$ (the pullback, along the map $\mathbb{A}^1_K \to \mathbb{A}^1_{\mathbb{F}_q}$ classifying $f$, of the sheaf attached to the Artin-Schreier covering $y \mapsto y^q - y$ of $\mathbb{A}^1_{\mathbb{F}_q}$, with Galois group $\mathbb{F}_q$, and the character $\psi^{-1}$). Let $M_{\mathbb{A}^1}$ be the constant sheaf with value $M$, and let $H^i_c(\mathbb{A}^1_K, -)$ be étale cohomology with compact supports, computed with the compactification $j\colon \mathbb{A}^1_K \hookrightarrow \mathbb{P}^1_K$: $H^i_c(\mathbb{A}^1_K, G) = H^i(\mathbb{P}^1_K, j_! G)$. Then
--
--   1. $H^0_c(\mathbb{A}^1_K, \mathcal{L}_\psi(f) \otimes M_{\mathbb{A}^1}) = 0$;
--   2. $H^1_c(\mathbb{A}^1_K, \mathcal{L}_\psi(f) \otimes M_{\mathbb{A}^1})$ is a free $\Lambda$-module of rank $r(N - 1)$.
--
--   (For $M = \Lambda$ this is the classical computation of Deligne: $\mathcal{L}_\psi(f)$ is lisse of rank one on $\mathbb{A}^1_K$ with Swan conductor $N$ at $\infty$, so by the Grothendieck-Ogg-Shafarevich formula $\chi_c(\mathbb{A}^1_K, \mathcal{L}_\psi(f)) = 1 - N$; $H^0_c = 0$ because $\mathbb{A}^1_K$ is affine and $H^2_c = 0$ because $\mathcal{L}_\psi(f)$ is wildly ramified at $\infty$ (this uses that $\psi$ stays nontrivial modulo $\lambda$), so $H^1_c$ is free of rank $N - 1$. For $N = 1$ both groups vanish. This rank is the source of the Weil bound $|\sum_{x \in \mathbb{F}_q} \psi(f(x))| \le (N - 1)\sqrt{q}$.)
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_Lisse2D_011`, whose import closure is a library of étale sheaf theory on schemes built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects are: `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ` (with the tensor product `⊗` of its monoidal structure, the sheafified tensor product over $\Lambda$); `A1 K` = `Spec (CommRingCat.of K[X])` with structure map `A1.toSpecK K`; `γA K[X] f` = $f$ as a global section of `A1 K` (through `Scheme.ΓSpecIso`) and `ιA Fq K[X]` = the $\mathbb{F}_q$-structure `Fq →+* Γ(A1 K, ⊤)` (`γA` composed with `algebraMap Fq K[X]`); `Lpsi Fq Λ ψ X ι f` = the pullback of the universal Artin-Schreier sheaf `Lu` on `Spec` $(\mathbb{F}_q[y]^{\mathbb{F}_q}) \cong \mathbb{A}^1_{\mathbb{F}_q}$ (the sheaf of the Galois cover $\operatorname{Spec}\mathbb{F}_q[y]$ with group $\mathbb{F}_q$ acting by translation and the representation $c \mapsto \psi(-c)$ on $\Lambda$) along the classifying map of $f$ (`y^q - y ↦ f`), for the $\mathbb{F}_q$-structure `ι`; `constSh Λ X M` = the constant sheaf with value the $\Lambda$-module `M`; `A1.cpt K` = the compactification $\mathbb{A}^1_K \subset \mathbb{P}^1_K \to \operatorname{Spec} K$ (a `Cpt (A1.toSpecK K)`: open immersion `j` = the standard chart of `P1 K` = `Proj K[X₀, X₁]`, closed immersion `i` = the identity, proper map `fbar : P1 K ⟶ Spec K`); `c.Hc Λ S G n` = `Ext^n(Λ_P, i_* j_! (cut Λ S G))` in the category of étale sheaves of $\Lambda$-modules on the compactifying scheme `P` (`lsh` = the left adjoint $j_!$ of restriction along the open immersion, `push` = sheaf pushforward), where `cut Λ S G` restricts `G` to a locally closed subset `S` and extends by zero (for `S = Set.univ` it is isomorphic to `G`), so `(A1.cpt K).Hc Λ Set.univ G n` $= H^n(\mathbb{P}^1_K, j_! G) = H^n_c(\mathbb{A}^1_K, G)$. The prime $p$ is `ringChar Fq` and $N$ is `f.natDegree`; vanishing is `Subsingleton`, and freeness of rank $r(N-1)$ is `Nonempty (Module.Basis (Fin r × Fin (f.natDegree - 1)) Λ _)`. The statement is not vacuous: e.g. $\mathbb{F}_q = \mathbb{F}_2$, $K = \overline{\mathbb{F}}_2$, $\ell = 3$, $\Lambda = \mathbb{Z}/3$, $m = 1$, $\lambda = 0$, $\psi(1) = -1$ (so $\psi(1) - 1 = 1$ is a unit), $f = T^3$, $M = \Lambda$, $r = 1$ satisfy all hypotheses.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques, §3 (cohomology of Artin-Schreier sheaves L_ψ(f) on the affine line); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups (Ann. of Math. Studies 116), Ch. 2 (Grothendieck-Ogg-Shafarevich, Swan conductors of L_ψ(f)); lemma COUNT of S4-EtOrth of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_1a.hex_60.Def_RPLib_FX_Lisse2D_011

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi

theorem RamanujanPetersson.EtOrth.lpsi_count_affineLine_tensor_free
    (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
    [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [Finite Λ]
    (l : ℕ) (hl : l.Prime) (hlK : (l : K) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (lam : Λ) (hlam : IsLocalRing.maximalIdeal Λ = Ideal.span {lam})
    (ψ : AddChar Fq Λ) (hψ : ∃ a, IsUnit (ψ a - 1))
    (f : K[X]) (h1 : 1 ≤ f.natDegree) (hpN : ¬ ringChar Fq ∣ f.natDegree)
    (M : Type) [AddCommGroup M] [Module Λ M] (r : ℕ) (b : Module.Basis (Fin r) Λ M) :
    Subsingleton ((A1.cpt K).Hc Λ Set.univ
      (Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] f) ⊗ constSh Λ (A1 K) (ModuleCat.of Λ M)) 0) ∧
    Nonempty (Module.Basis (Fin r × Fin (f.natDegree - 1)) Λ ((A1.cpt K).Hc Λ Set.univ
      (Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] f) ⊗ constSh Λ (A1 K) (ModuleCat.of Λ M)) 1)) := by
  sorry
