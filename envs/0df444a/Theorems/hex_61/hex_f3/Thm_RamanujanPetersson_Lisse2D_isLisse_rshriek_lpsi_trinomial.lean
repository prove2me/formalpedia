-- Prove2me | Theorems.hex_61.hex_f3.Thm_RamanujanPetersson_Lisse2D_isLisse_rshriek_lpsi_trinomial
-- name    : RamanujanPetersson.Lisse2D.isLisse_rshriek_lpsi_trinomial
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T17:36:56.37278+00:00
-- url     : https://prove2.me/theorems/61f3daa9-8ffb-54a5-8e14-a57743b9887c
-- title:
--   Artin-Schreier family on the affine plane: $R^1\mathrm{pr}_!\mathcal{L}_\psi(T^N + z_0T + z_1T^e)$ is lisse of rank $N-1$, and $R^0$, $R^{\ge 3}$ vanish
-- statement:
--   Let $\mathbb{F}_q$ be a finite field, $K$ an algebraically closed field that is algebraic over $\mathbb{F}_q$ (so $K$ is an algebraic closure of $\mathbb{F}_q$; let $p$ be its characteristic), $\ell$ a prime with $\ell \ne 0$ in $K$, and $\Lambda$ a finite local ring whose maximal ideal is principal, $\mathfrak{m}_\Lambda = (\lambda)$, with $\ell^m = 0$ in $\Lambda$ for some $m$. Let $\psi\colon (\mathbb{F}_q, +) \to (\Lambda, \cdot)$ be an additive character such that $\psi(a) - 1$ is a unit of $\Lambda$ for some $a \in \mathbb{F}_q$. Let $N, e$ be natural numbers with $1 < N$, $e < N$ and $p \nmid N$.
--
--   Let $\mathbb{A}^2_K = \operatorname{Spec} K[z_0, z_1]$, let $\mathbb{A}^1_K = \operatorname{Spec} K[T]$, and on $\mathbb{A}^1_K \times_K \mathbb{A}^2_K$ let $\mathcal{L}_\psi(f)$ be the Artin-Schreier sheaf of $\Lambda$-modules of the function $f = T^N + z_0 T + z_1 T^e$ (the pullback, along the map to $\mathbb{A}^1_{\mathbb{F}_q}$ classifying $f$, of the sheaf attached to the Artin-Schreier covering $y \mapsto y^q - y$ of $\mathbb{A}^1_{\mathbb{F}_q}$, with Galois group $\mathbb{F}_q$, and the character $\psi^{-1}$). Let $\mathrm{pr}\colon \mathbb{A}^1_K \times_K \mathbb{A}^2_K \to \mathbb{A}^2_K$ be the projection and, for $q \ge 0$, $G_q = R^q\mathrm{pr}_!\,\mathcal{L}_\psi(f)$, computed with the compactification $\mathbb{A}^1 \times \mathbb{A}^2 \subset \mathbb{P}^1 \times \mathbb{A}^2 \to \mathbb{A}^2$: $G_q = R^q\overline{\mathrm{pr}}_*(j_!\,\mathcal{L}_\psi(f))$ for the open immersion $j$ and the projection $\overline{\mathrm{pr}}\colon \mathbb{P}^1_K \times_K \mathbb{A}^2_K \to \mathbb{A}^2_K$ (sheaves on the small étale sites). Then
--
--   1. $G_1$ is lisse: every point of $\mathbb{A}^2_K$ has an étale neighbourhood $U$ on which $G_1|_U$ is isomorphic to the constant sheaf of a finitely generated $\Lambda$-module;
--   2. for every closed point $y$ of $\mathbb{A}^2_K$, the stalk of $G_1$ at the geometric point over $y$ is a free $\Lambda$-module of rank $N - 1$;
--   3. $G_0 = 0$;
--   4. $G_q = 0$ for every $q \ge 3$.
--
--   (Fibrewise this is the classical computation $H^i_c(\mathbb{A}^1_K, \mathcal{L}_\psi(g)) = 0$ for $i \ne 1$ and $\operatorname{rank} H^1_c = \deg g - 1$ for a polynomial $g$ of degree prime to $p$, via the Grothendieck-Ogg-Shafarevich formula; the statement is its version in the two-parameter family $g = T^N + a T + b T^e$ over $\mathbb{A}^2$, with lisseness of the family. The vanishing of $G_2$ is not part of this statement.)
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_Lisse2D_181`, whose import closure is a library of étale sheaf theory on schemes built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The family $(G_q)_q$ is given as `G : ℕ → EtSh Λ (AnP K 2)` with the defining equation `hG`. The objects are: `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `AnP K 2` = `Spec (CommRingCat.of (MvPolynomial (Fin 2) K))` with structure map `AnP.toSpecK K 2`; `zc K i` = the coordinate `MvPolynomial.X i` as a global section of `AnP K 2`; `A1 K` = `Spec (CommRingCat.of K[X])` with structure map `A1.toSpecK K`; `A1.cpt K` = the compactification $\mathbb{A}^1_K \subset \mathbb{P}^1_K \to \operatorname{Spec} K$ (a `Cpt (A1.toSpecK K)`: open immersion `j` = the standard chart of `P1 K` = `Proj K[X₀, X₁]`, closed immersion `i` = the identity, proper map `fbar : P1 K ⟶ Spec K`); `c.baseChange g` = the base change `X ×_B B' ⊆ P ×_B B' → B'` of a compactification `c` of `f : X ⟶ B` along `g : B' ⟶ B` (a compactification of `pullback.snd f g`); `c.Rshriek Λ q` = `c.ext Λ ⋙ (push c.fbar Λ).rightDerived q` with `c.ext Λ = lsh c.j Λ ⋙ push c.i Λ` (`lsh` = the left adjoint $j_!$ of restriction along the open immersion, `push` = sheaf pushforward), i.e. $R^q f_! = R^q\overline{f}_* \circ i_* j_!$; `famFn K gS P₀ Q₁ Q₂ z₁ z₂` = the global function $P_0(T) + z_1 Q_1(T) + z_2 Q_2(T)$ on `pullback (A1.toSpecK K) gS` $= \mathbb{A}^1_T \times_K S$ (here $S = \mathbb{A}^2_K$, so the function is $T^N + z_0 T + z_1 T^e$); `famSh Fq K Λ ψ gS Fn M` = `Lpsi Fq Λ ψ _ (ιP Fq K gS) Fn ⊗ (pull (pullback.fst _ _) Λ).obj M`, here with `M = unitSh Λ (A1 K)` the constant sheaf $\Lambda$, so it is $\mathcal{L}_\psi(f) \otimes \Lambda \cong \mathcal{L}_\psi(f)$; `Lpsi Fq Λ ψ X ι f` = the pullback of the universal Artin-Schreier sheaf `Lu` on `Spec` $(\mathbb{F}_q[y]^{\mathbb{F}_q}) \cong \mathbb{A}^1_{\mathbb{F}_q}$ (the sheaf of the Galois cover $\operatorname{Spec}\mathbb{F}_q[y]$ with group $\mathbb{F}_q$ acting by translation and the representation $c \mapsto \psi(-c)$ on $\Lambda$) along the classifying map of $f$ (`y^q - y ↦ f`), for the $\mathbb{F}_q$-structure `ι`; `IsLisse Λ G` = `∀ x, ∃ (U : X.Etale) (v : U.left), U.hom v = x ∧ ∃ M : ModuleCat Λ, Module.Finite Λ M ∧ Nonempty ((pull U.hom Λ).obj G ≅ constSh Λ U.left M)` (`constSh` = the constant sheaf); `geomPtAt y` = the geometric point `Spec (SeparableClosure κ(y)) ⟶ X` over `y` and `(geomPtAt y).stalkF Λ` its stalk functor; rank $N - 1$ is `Nonempty (Module.Basis (Fin (N - 1)) Λ _)`; `IsZero` is the zero object of the category of sheaves. The statement is not vacuous: e.g. $\mathbb{F}_q = \mathbb{F}_2$, $K = \overline{\mathbb{F}}_2$, $\ell = 3$, $\Lambda = \mathbb{Z}/3$, $m = 1$, $\lambda = 0$, $\psi(1) = -1$ (so $\psi(1) - 1 = 1$ is a unit), $N = 3$, $e = 2$ satisfy all hypotheses, and `hG` determines `G`.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques, §3 (cohomology of Artin-Schreier sheaves L_ψ(f) on the affine line); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups (Ann. of Math. Studies 116), Ch. 2 (Grothendieck-Ogg-Shafarevich, Swan conductors of L_ψ(f)); lemma R27 (G2 SUB-GATE) of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_3d.hex_43.Def_RPLib_FX_Lisse2D_181

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtFinite RamanujanPetersson.EtOrth
  RamanujanPetersson.Lisse2D

theorem RamanujanPetersson.Lisse2D.isLisse_rshriek_lpsi_trinomial
    (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
    [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [Finite Λ]
    (l : ℕ) (hl : l.Prime) (hlK : (l : K) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (lam : Λ) (hlam : IsLocalRing.maximalIdeal Λ = Ideal.span {lam})
    (ψ : AddChar Fq Λ) (hψ : ∃ a, IsUnit (ψ a - 1))
    (N e : ℕ) (hN : 1 < N) (he : e < N) (hpN : ¬ ringChar Fq ∣ N)
    (G : ℕ → EtSh Λ (AnP K 2))
    (hG : ∀ q, G q = (((A1.cpt K).baseChange (AnP.toSpecK K 2)).Rshriek Λ q).obj
      (famSh Fq K Λ ψ (AnP.toSpecK K 2) (famFn K (AnP.toSpecK K 2) (X ^ N) X (X ^ e) (zc K 0) (zc K 1))
        (unitSh Λ (A1 K)))) :
    IsLisse Λ (G 1) ∧
      (∀ y : AnP K 2, IsClosed ({y} : Set (AnP K 2)) →
        Nonempty (Module.Basis (Fin (N - 1)) Λ (((geomPtAt y).stalkF Λ).obj (G 1)))) ∧
      IsZero (G 0) ∧ ∀ q : ℕ, 3 ≤ q → IsZero (G q) := by
  sorry
