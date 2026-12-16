-- Prove2me | Theorems.hex_af.hex_8b.Thm_RamanujanPetersson_EtCupB_cupPairing_affineLine_perfect
-- name    : RamanujanPetersson.EtCupB.cupPairing_affineLine_perfect
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-16T13:03:01.431144+00:00
-- url     : https://prove2.me/theorems/af8b0aeb-5c81-5971-9e9c-96ef69905abd
-- title:
--   Poincaré duality for totally wild sheaves on the affine line: the cup product H^1_c(A^1, M) x H^1_c(A^1, M^dual) -> Lambda(-1) is perfect
-- statement:
--   Let $\mathbb F_q$ be a finite field of characteristic $p$, $K$ an algebraic closure of $\mathbb F_q$, and $\ell \ne p$ a prime. Let $\Lambda$ be a finite local commutative ring which is killed by $\ell^m$ for some $m > 0$ and is self-injective (for example $\Lambda = \mathbb Z/\ell^m$, or $\Lambda = \mathcal O_E/\lambda^k$ for a finite extension $E$ of $\mathbb Q_\ell$). For an étale sheaf $M$ of $\Lambda$-modules on the affine line $\mathbb A^1_K$ write $M^\vee = \mathcal Hom(M, \Lambda)$, write $H^q_c(\mathbb A^1_K, M)$ for its cohomology with compact support, computed from the compactification $\mathbb A^1_K \subset \mathbb P^1_K$, and let $\Lambda(-1)$ be the Tate twist for $\mu_{\ell^m}(K)$.
--
--   Let $M$ be a lisse sheaf on $\mathbb A^1_K$: étale locally constant with finitely generated projective values. Assume
--
--   1. (*$M$ is totally wild at $\infty$*) for every place above $\infty$ of the normalization of the projective line in a separable closure of $K(T)$, the decomposition group $D$ of the place contains a subgroup $P$, normalized by $D$, whose finite quotients by open normal subgroups of the Galois group have order invertible in $\Lambda$, such that $P$ has no nonzero invariant vector in the generic geometric stalk of $M$ (the wild inertia group is the main example of such a $P$);
--   2. $H^1_c(\mathbb A^1_K, M)$ and $H^1_c(\mathbb A^1_K, M^\vee)$ are free $\Lambda$-modules of finite rank.
--
--   **Then** $H^q_c(\mathbb A^1_K, M) = 0$ for all $q \ne 1$, the stalk of $R^1 f_! M$ (for $f : \mathbb A^1_K \to \operatorname{Spec} K$) and the stalks of $M^\vee$ at the closed points are finitely generated free $\Lambda$-modules, so that the cup product pairing below is defined, and this pairing
--   $$\langle\ ,\ \rangle_M : H^1_c(\mathbb A^1_K, M) \otimes_\Lambda H^1_c(\mathbb A^1_K, M^\vee) \longrightarrow \Lambda(-1)$$
--   is perfect: the map
--   $$H^1_c(\mathbb A^1_K, M) \longrightarrow \operatorname{Hom}_\Lambda\big(H^1_c(\mathbb A^1_K, M^\vee),\, \Lambda(-1)\big), \qquad x \longmapsto \big(y \mapsto \langle x, y\rangle_M\big)$$
--   is bijective. Here $\langle\ ,\ \rangle_M$ is the composite
--   $$H^1_c(\mathbb A^1_K, M) \otimes H^1_c(\mathbb A^1_K, M^\vee) \xrightarrow{\ \sim\ } H^2_c(\mathbb A^2_K, M \boxtimes M^\vee) \xrightarrow{\ \Delta^*\ } H^2_c(\mathbb A^1_K, M \otimes M^\vee) \xrightarrow{\ \mathrm{ev}\ } H^2_c(\mathbb A^1_K, \Lambda) \xrightarrow{\ \mathrm{tr}\ } \Lambda(-1)$$
--   of the Künneth isomorphism, the restriction to the diagonal $\Delta : \mathbb A^1_K \to \mathbb A^2_K$, the evaluation $M \otimes M^\vee \to \Lambda$ and the trace map.
--
--   (This is Poincaré duality on the affine line for totally wild lisse sheaves, in the form in which only cohomology with compact support occurs: for such sheaves the map $H^1_c \to H^1$ is an isomorphism, so the duality between $H^1_c(M)$ and $H^1(M^\vee)(1)$ becomes a self-duality of $H^1_c$. It applies to the sheaves $G \otimes \mathcal L_\psi(x t)$ in the theory of the $\ell$-adic Fourier transform and is the fibrewise statement behind the duality $\mathrm{NFT}(G^\vee) \cong \mathcal Hom(\mathrm{NFT}(G), \Lambda(-1))$ of naive Fourier transforms.)
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_EtCupB_026`, whose import closure is a library of étale sheaf theory (compact support, proper base change, the Künneth isomorphism, Tate twists and the trace of affine lines, the cup pairing, wild inertia) built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects are: `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`, with its tensor product `⊗`; `push f Λ` = the direct image functor, `homSh F G` = the internal Hom, `unitSh Λ X` = the constant sheaf $\Lambda$, and `dualSh M = homSh M (unitSh Λ X)` = $M^\vee$; `A1 K = Spec (CommRingCat.of K[X])`. `A1.cpt K` = the compactification $\mathbb A^1_K \subset \mathbb P^1_K \to \operatorname{Spec} K$, and for a compactification `c` with extension by zero `c.ext Λ` the functor `c.Rshriek Λ q` = `c.ext Λ ⋙ (push c.fbar Λ).rightDerived q` is $R^q f_!$; for `A1.cpt K` it is $H^q_c(\mathbb A^1_K, -)$, as a sheaf on `Spec K`. The type `(A1.cpt K).Hc Λ Set.univ M 1` is the same group in the form `Ext (unitSh Λ _) ((A1.cpt K).ext Λ |>.obj M) 1` on $\mathbb P^1_K$ (the argument `Set.univ` selects the whole line, as the group is defined for sheaves cut down to a locally closed subset), so `hB` and `hB'` say that $H^1_c(M)$ and $H^1_c(M^\vee)$ have bases with `r` and `r'` elements. `tw K Λ N X n` = the constant sheaf $\Lambda(n)$ on $X$, with value the $n$-th twist of $\Lambda$ by $\mu_N(K)$, $N = \ell^m$.
--
--   `IsLisseProj Λ M` = `∀ x, ∃ (V : X.Etale) (v : V.left), V.hom v = x ∧ ∃ N : ModuleCat Λ, Module.Finite Λ N ∧ Module.Projective Λ N ∧ Nonempty ((pull V.hom Λ).obj M ≅ constSh Λ V.left N)`. `EtH2W.WInf K M` is condition 1: `WildBase t j M'` on the chart `Spec K[X]`, $X = 1/T$, of $\mathbb P^1_K$ at $\infty$, with `t` the point $X = 0$, `j` the inclusion of the overlap with $\mathbb A^1_K$ and `M'` the restriction of `M` to the overlap, where `WildBase` says: for every prime `Q` above `t` of the integral closure of `K[X]` in the separable closure of its fraction field there is a subgroup `Pw` of the Galois group which is contained in the stabilizer of `Q`, is normalized by it, satisfies `ProUnit Λ Pw` (the index of `N ∩ Pw` in `Pw` is a unit of `Λ` for every open normal subgroup `N`), and has no nonzero fixed vector in the stalk of `M'` at the generic geometric point. `FreeClosedStalks Λ L` = `∀ y, IsClosed {y} → Module.Free Λ (((geomPtAt y).stalkF Λ).obj L) ∧ Module.Finite Λ (((geomPtAt y).stalkF Λ).obj L)`, where `geomPtAt y` is the geometric point `Spec (SeparableClosure κ(y))` over `y`.
--
--   `cupAbs K Λ p l hl m hΛ M hV hR hD` is the pairing $\langle\ ,\ \rangle_M$, a morphism of sheaves `(R^1 f_! M) ⊗ (R^1 f_! (dualSh M)) ⟶ tw K Λ (l ^ m) _ (-1)` on `Spec K`. It is `ext11 … M (dualSh M) hV hR hD ≫ diagRes Λ c 2 _ ≫ (c.Rshriek Λ 2).map (diagTens Λ M (dualSh M) ≫ evU M) ≫ trA …` for `c = A1.cpt K`: `ext11` is the inverse of the component of bidegree $(1,1)$ of the Künneth isomorphism, `diagRes` the restriction to the diagonal on $R^2(-)_!$, `diagTens` the canonical map $\Delta^*(M \boxtimes M^\vee) \to M \otimes M^\vee$, `evU` the evaluation, and `trA` the trace, built from the isomorphism `A1.rTrK` ($H^2_c(\mathbb A^1_K, \Lambda(1)) \cong \Lambda$) and the trivializations of $\Lambda(1)$ and $\Lambda(-1)$ by one and the same primitive $\ell^m$-th root of unity of $K$. The definition takes the facts needed for the Künneth isomorphism as arguments: `hV` ($R^q f_! M = 0$ for $q \ne 1$), `hR` (finite free stalks of $R^1 f_! M$) and `hD` (finite free stalks of $M^\vee$). They are proofs of propositions and are part of the conclusion, which is why it is written `∃ hV hR hD, ∀ y, Function.Bijective …`. For a morphism `μ : A ⊗ B ⟶ C` of sheaves and a geometric point `s`, `cPair s μ : A_s →ₗ[Λ] B_s →ₗ[Λ] C_s` is the curried map on stalks; `y` is the point of `Spec K`, where the stalk of a sheaf is its module of global sections, so `Function.Bijective (cPair (geomPtAt y) (cupAbs …))` says that $x \mapsto \langle x, -\rangle_M$ is bijective. As both modules are finitely generated and free, this implies that the other map $y \mapsto \langle -, y\rangle_M$ is bijective too.
--
--   `Algebra.IsAlgebraic Fq K` with `IsAlgClosed K` says that $K$ is an algebraic closure of the finite field, `ExpChar K p` and `PerfectRing K p` hold automatically, `hl` says that $\ell$ is invertible in $K$, `hΛ` that $\ell^m \Lambda = 0$, and `Module.Injective Λ Λ` that $\Lambda$ is self-injective. The hypotheses are satisfiable by nonzero sheaves: classically, for an Artin-Schreier sheaf $M = \mathcal L_\psi(x^N)$ with $N \ge 2$ prime to $p$, $M$ is totally wild at $\infty$ with $M^\vee = \mathcal L_{\psi^{-1}}(x^N)$, and both $H^1_c$ are free of rank $N - 1$.
-- source:
--   P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 137-252; G. Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil, Publ. Math. IHES 65 (1987), 131-210; N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_74.hex_1d.Def_RPLib_FX_EtCupB_026
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA
  RamanujanPetersson.EtCupB

theorem RamanujanPetersson.EtCupB.cupPairing_affineLine_perfect
    (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field K] [IsAlgClosed K]
    [Algebra Fq K] [Algebra.IsAlgebraic Fq K] [ExpChar K p] [PerfectRing K p]
    (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ] [Module.Injective Λ Λ]
    (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (hlp : l ≠ p) (m : ℕ) (hm : 0 < m) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)
    (M : EtSh Λ (A1 K)) (hM : IsLisseProj Λ M) (hW : RamanujanPetersson.EtH2W.WInf K M) (r r' : ℕ)
    (hB : Nonempty (Module.Basis (Fin r) Λ ((A1.cpt K).Hc Λ Set.univ M 1)))
    (hB' : Nonempty (Module.Basis (Fin r') Λ ((A1.cpt K).Hc Λ Set.univ (dualSh M) 1))) :
    ∃ (hV : ∀ q : ℕ, q ≠ 1 → IsZero (((A1.cpt K).Rshriek Λ q).obj M))
      (hR : FreeClosedStalks Λ (((A1.cpt K).Rshriek Λ 1).obj M)) (hD : FreeClosedStalks Λ (dualSh M)),
      ∀ y : ↥(Spec (CommRingCat.of K)),
        Function.Bijective (cPair (geomPtAt y) (cupAbs K Λ p l hl m hΛ M hV hR hD)) := by
  sorry
