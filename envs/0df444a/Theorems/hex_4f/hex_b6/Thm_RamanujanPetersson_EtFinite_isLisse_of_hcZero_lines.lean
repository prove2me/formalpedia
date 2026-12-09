-- Prove2me | Theorems.hex_4f.hex_b6.Thm_RamanujanPetersson_EtFinite_isLisse_of_hcZero_lines
-- name    : RamanujanPetersson.EtFinite.isLisse_of_hcZero_lines
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T04:10:36.826212+00:00
-- url     : https://prove2.me/theorems/4fb630e4-1e41-5751-afab-7cc336865a8a
-- title:
--   Lisse criterion on affine space: an étale sheaf on $\mathbb{A}^n_K$ with $H^0_c = 0$ on every line and free closed stalks of constant size is lisse
-- statement:
--   Let $K$ be an algebraically closed field, $\Lambda$ a finite commutative ring, $n \ge 1$, and $\mathbb{A}^n_K = \operatorname{Spec} K[X_0, \dots, X_{n-1}]$. For $z, d \in K^n$ let $\varphi_{z,d}\colon \mathbb{A}^1_K = \operatorname{Spec} K[T] \to \mathbb{A}^n_K$ be the parametrised line $t \mapsto z + t\,d$ (on rings $X_i \mapsto z_i + d_i T$). Let $G$ be a sheaf of $\Lambda$-modules on the small étale site of $\mathbb{A}^n_K$, and for a point $y$ write $G_{\bar y}$ for the stalk of $G$ at the geometric point $\bar y$ over $y$ given by a separable closure of the residue field $\kappa(y)$. Assume
--
--   1. for every $z \in K^n$ and every $d \in K^n \setminus \{0\}$, the compactly supported cohomology $H^0_c(\mathbb{A}^1_K, \varphi_{z,d}^* G)$ vanishes, computed with the compactification $\mathbb{A}^1_K \subset \mathbb{P}^1_K \to \operatorname{Spec} K$, i.e. $H^0_c(\mathbb{A}^1_K, F) = \operatorname{Hom}(\Lambda_{\mathbb{P}^1_K}, j_! F) = H^0(\mathbb{P}^1_K, j_! F)$ for the open immersion $j\colon \mathbb{A}^1_K \to \mathbb{P}^1_K$;
--   2. there is $N \in \mathbb{N}$ such that for every closed point $y$ of $\mathbb{A}^n_K$ the stalk $G_{\bar y}$ is a free and finitely generated $\Lambda$-module with exactly $N$ elements.
--
--   Then $G$ is lisse: for every point $x$ of $\mathbb{A}^n_K$ there are an étale morphism $U \to \mathbb{A}^n_K$, a point $v \in U$ over $x$ and a finitely generated $\Lambda$-module $M$ such that $G|_U$ is isomorphic to the constant sheaf $M_U$.
--
--   (For $n = 2$ this is the step \"no punctual sections on lines + constant stalk rank on closed points $\Rightarrow$ lisse\" for sheaves on a surface: hypothesis 1 rules out nonzero sections with nowhere dense support, which together with the purity of the branch locus over the regular ring $K[X_0, \dots, X_{n-1}]$ forces $G$ to be locally constant.)
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_EtFinite_004`, whose import closure is a library of étale sheaf theory on schemes built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects in the statement are: `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `AnP K n` = `Spec (CommRingCat.of (MvPolynomial (Fin n) K))`; `A1 K` = `Spec (CommRingCat.of K[X])`; `line K n z d : A1 K ⟶ AnP K n` = `Spec.map` of `MvPolynomial.eval₂Hom C (fun i => C (z i) + C (d i) * X)`; `pull f Λ` = the sheaf pullback $f^*$ along the induced functor of small étale sites; `A1.cpt K` = the compactification of `A1 K ⟶ Spec K` by the open chart `A1 K ⟶ P1 K` of the projective line (closed immersion the identity of `P1 K`, proper map `P1 K ⟶ Spec K`); `HcZero c F` = `Subsingleton (c.Hc Λ Set.univ F 0)`, where `c.Hc Λ Set.univ F 0` is `Abelian.Ext` of degree $0$ from the constant sheaf $\Lambda_P$ to $i_* j_! F$ (`j_!` = the left adjoint `lsh` of the restriction along the open immersion); `geomPtAt y` = the geometric point `Spec (SeparableClosure κ(y)) ⟶ X` over `y` and `(geomPtAt y).stalkF Λ` its stalk functor (the fibre functor of the point of the étale topos); `IsLisse Λ G` = `∀ x, ∃ (U : X.Etale) (v : U.left), U.hom v = x ∧ ∃ M : ModuleCat Λ, Module.Finite Λ M ∧ Nonempty ((pull U.hom Λ).obj G ≅ constSh Λ U.left M)`, where `constSh` is the constant sheaf. Hypothesis 2 is `hfree` (free and finite) together with `hc` (`Nat.card` of the stalk is `N`) for every `y` with `IsClosed {y}`. The statement is not vacuous: the hypotheses hold for the constant sheaf $\Lambda$ (its pullback to $\mathbb{A}^1_K$ is constant, and a section of $j_!\Lambda$ on the connected $\mathbb{P}^1_K$ vanishes at $\infty$, hence everywhere), and hypothesis 1 is essential: for a closed point $x$ with open complement $u\colon V \to \mathbb{A}^n_K$, the sheaf $x_*\Lambda \oplus u_!\Lambda_V$ has all closed stalks free of rank one but is not lisse when $\Lambda \neq 0$, and it violates hypothesis 1 on lines through $x$.
-- source:
--   SGA 4, Exposé IX, §2 (locally constant and constructible sheaves); SGA 1, Exposé X, Théorème 3.1 (purity of the branch locus, Zariski-Nagata); lemma R27 (LISSE-SURF) of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_22.hex_c5.Def_RPLib_FX_EtFinite_004

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtFinite

theorem RamanujanPetersson.EtFinite.isLisse_of_hcZero_lines
    {K : Type} [Field K] [IsAlgClosed K] {Λ : Type} [CommRing Λ] [Finite Λ] {n : ℕ} (hn : 0 < n)
    (G : EtSh Λ (AnP K n))
    (h : ∀ z d : Fin n → K, d ≠ 0 → HcZero (A1.cpt K) ((pull (line K n z d) Λ).obj G)) (N : ℕ)
    (hfree : ∀ y : AnP K n, IsClosed ({y} : Set (AnP K n)) →
      Module.Free Λ (((geomPtAt y).stalkF Λ).obj G) ∧ Module.Finite Λ (((geomPtAt y).stalkF Λ).obj G))
    (hc : ∀ y : AnP K n, IsClosed ({y} : Set (AnP K n)) →
      Nat.card (((geomPtAt y).stalkF Λ).obj G) = N) :
    IsLisse Λ G := by
  sorry
