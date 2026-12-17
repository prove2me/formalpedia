-- Prove2me | Theorems.hex_c8.hex_15.Thm_RamanujanPetersson_RankinFamily_rankinFamily_pure
-- name    : RamanujanPetersson.RankinFamily.rankinFamily_pure
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-17T01:12:23.433557+00:00
-- url     : https://prove2.me/theorems/c81573c1-15ca-54b7-9a6c-12df8b08fa46
-- title:
--   Katz's Rankin argument: a lisse l-adic sheaf on the affine plane over F_q with big geometric monodromy that satisfies the pointwise duality hypothesis K8a is pure of weight 1
-- statement:
--   Let $p$ be a prime, $\mathbb F_q$ a finite field with $q = p^e$ elements, $\ell \ne p$ a prime, and $\mathbb A^2 = \operatorname{Spec} \mathbb F_q[x, y]$. Let $\mathcal O$ be an $\ell$-adic coefficient ring, written as the inverse limit of a tower of finite local rings $\Lambda_n$ (for example the ring of integers of a finite extension of $\mathbb Q_\ell$ with $\Lambda_n = \mathcal O/\lambda^n$), let $E$ be its fraction field and $\iota : E \to \mathbb C$ a field embedding. Let $\mathcal F$ be a lisse $\mathcal O$-sheaf of rank $d$ on $\mathbb A^2$, that is a compatible family of continuous representations $\rho_n : \pi_1(\mathbb A^2) \to GL_d(\Lambda_n)$ with limit $\rho : \pi_1(\mathbb A^2) \to GL_d(\mathcal O)$. Assume:
--
--   1. **(big geometric monodromy)** for an algebraically closed field $\Omega_0 \supseteq \mathcal O$, the Zariski closure $G_{\mathrm{geom}}$ of $\rho(\pi_1^{\mathrm{geo}}(\mathbb A^2))$ in $GL_d(\Omega_0)$ acts irreducibly on $\Omega_0^d$, and it is finite, or contains $SL_d$, or equals the isometry group $\{g : g^{T} B g = B\}$ of a nondegenerate bilinear form $B$ (an orthogonal or symplectic group) or its intersection with $SL_d$;
--   2. **(Katz's hypothesis K8a, pointwise)** at every closed point $x$ and every $m$ with $\deg x \mid m$, the eigenvalues of $A = \iota\,\rho(\mathrm{Frob}_{x}^{-m/\deg x})$ (a geometric Frobenius over $\mathbb F_{q^m}$) satisfy: the multiset of eigenvalues of $q^m A^{-1}$ is the complex conjugate of the multiset of eigenvalues of $A$ (equivalently, the traces of all powers of a matrix with the characteristic polynomial of $q^m A^{-1}$ are the complex conjugates of the traces of the powers of $A$). This is the pointwise form of $\mathcal F^\vee \cong \overline{\mathcal F}(1)$ on traces.
--
--   **Then** $\mathcal F$ is pure of weight $1$: at every closed point, for every such $m$, every eigenvalue $\alpha$ of $\iota\,\rho(\mathrm{Frob}_{x}^{-m/\deg x})$ satisfies
--   $$|\alpha|^2 = q^m, \qquad\text{that is}\qquad |\alpha| = q^{m/2}.$$
--
--   (This is the purity step of Katz's proof of Deligne's main theorem of Weil II by Rankin's method, in N. M. Katz, *L-functions and monodromy: four lectures on Weil II*, pp. 23-26: hypothesis K8a makes the traces of $\mathcal F \otimes \mathcal F^\vee$ real and nonnegative up to positive factors, the big monodromy controls the $H^2_c$ of all tensor powers $(\mathcal F \otimes \mathcal F^\vee)^{\otimes k}$ on Katz's space-filling curves $C_r : y^{q^r} - y = x(x^{q^r} - x)$, and Rankin's domination of the $L$-series on these curves forces $|\alpha|^2 \le q^m$ and then equality.)
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_RkF_018`, whose import closure is a library on étale fundamental groups, $\ell$-adic sheaves and algebraic groups built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The plane is `Fq[X][X]` with fraction field `FractionRing Fq[X][X]`.
--
--   `Pi1 A K` is the group of `K`-automorphisms of `maxUnram A K` (the compositum, inside `AlgebraicClosure K`, of the finite Galois subextensions unramified over `A`) with the Krull topology; for `A = Fq[X][X]` this is $\pi_1(\mathbb A^2)$. `proChart A K A` is the integral closure of `A` in `maxUnram A K` with its action of `Pi1 A K`. `pi1geo A K q` is the subgroup of the `σ` fixing every `x` with `x ^ q ^ n = x` for some `n ≥ 1`, the geometric fundamental group.
--
--   `CoeffTower O` is a tower of rings `T.Λ n` with transition maps `T.t n : T.Λ (n+1) →+* T.Λ n` and projections `T.π n : O →+* T.Λ n` which identify `O` with the inverse limit. `OTower T l`: every `T.Λ (n+1)` is local with principal maximal ideal, every `T.Λ n` is finite, the transition maps are surjective with principal kernel, every `T.Λ n` is killed by a power of `l`, and `T.Λ (n+1)` is free of finite rank over some `ZMod (l ^ N)`. `PinkTower T l`: `O ⧸ (l)` and every `T.Λ n` are finite, `T.Λ n` is killed by a power of `l`, and for every `k` the kernel of some `T.π n` lies in `(l ^ k)`. `RepTower T G d` is a compatible family of representations `ρ n` of `G` on `Fin d → T.Λ n` with open kernels; `F0inf F g : Matrix (Fin d) (Fin d) O` is the limit of the matrices of `ρ n g`, and `glΩ F Ω₀ : G →* GL (Fin d) Ω₀` is `F0inf F` followed by `algebraMap O Ω₀`.
--
--   `zclosure H` is the Zariski closure of a subgroup `H` of `GL (Fin d) Ω₀`. `GeomMono G` says that `G` leaves no subspace of `Fin d → Ω₀` invariant other than `⊥` and `⊤`, and that `G` is finite, or contains `detOne` (the matrices of determinant `1`), or equals `isoSub B` or `isoSub B ⊓ detOne` for a nondegenerate matrix `B`, where `isoSub B = {g | gᵀ * B * g = B}`.
--
--   `FrobFam Ω p` is a family of ring endomorphisms `Fr.fr n` of `Ω` with `Fr.fr n z = z ^ p ^ n`. A point of degree dividing `m` is a ring map `u : Fq[X][X] →+* Ω` whose values are fixed by `Fr.fr (e * m)`, the `q^m`-power map. `IsFrobPt A K Fr u σ` says that `σ` is a Frobenius element at `u`: some extension `w : proChart A K A →+* Ω` of `u` satisfies `w (σ • b) = Fr (w b)` for all `b`. So `σ` is an arithmetic Frobenius and `F0inf F σ⁻¹` is the matrix of the geometric Frobenius.
--
--   `K8aA2 Fq F ι' p e` is hypothesis 2: for all such `Ω, Fr, m > 0, u, σ`, the matrix `M = (F0inf F σ⁻¹).map ι'` satisfies `K8aMat M (q ^ m)`, which says that there is a complex matrix `M'` with `M'.charpoly = ((q ^ m : ℂ) • M⁻¹).charpoly` and `(M' ^ k).trace = conj ((M ^ k).trace)` for all `k ≥ 1`.
--
--   The conclusion is stated for the roots of the characteristic polynomial of `(F0inf F σ⁻¹).map (ι.comp (algebraMap O E))`. The hypothesis `0 < e` is implied by `hq`.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (Rankin's method, the proof that G is pure, pp. 23-26); N. M. Katz, Space filling curves over finite fields, Math. Res. Lett. 6 (1999), 613-624; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980)

import Mathlib
import Definitions.hex_74.hex_40.Def_RPLib_FX_RkF_018
set_option autoImplicit false

open Polynomial
open RamanujanPetersson RamanujanPetersson.Lefschetz RamanujanPetersson.SpaceFillA RamanujanPetersson.SpaceFillB
  RamanujanPetersson.CurveCoh RamanujanPetersson.AlgGrpA RamanujanPetersson.RankinFamily

theorem RamanujanPetersson.RankinFamily.rankinFamily_pure
    (p : ℕ) [Fact p.Prime] (Fq : Type) [Field Fq] [Fintype Fq] [CharP Fq p] (e : ℕ)
    (hq : Fintype.card Fq = p ^ e) (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    (O : Type) [CommRing O] (T : CoeffTower O) (hT : OTower T l) (hP : PinkTower T l) (d : ℕ)
    (F : RepTower T (Pi1 Fq[X][X] (FractionRing Fq[X][X])) d)
    (E : Type) [Field E] [Algebra O E] [IsFractionRing O E] (ι : E →+* ℂ)
    (Ω₀ : Type) [Field Ω₀] [IsAlgClosed Ω₀] [Algebra O Ω₀] (hΩ₀ : Function.Injective (algebraMap O Ω₀))
    (hmono : GeomMono (zclosure ((pi1geo Fq[X][X] (FractionRing Fq[X][X]) (Fintype.card Fq)).map (glΩ F Ω₀))))
    (hK8 : K8aA2 Fq F (ι.comp (algebraMap O E)) p e)
    (Ω : Type) [Field Ω] (Fr : FrobFam Ω p) (m : ℕ) (hm : 0 < m) (u : Fq[X][X] →+* Ω)
    (hu : ∀ a, Fr.fr (e * m) (u a) = u a) (σ : Pi1 Fq[X][X] (FractionRing Fq[X][X]))
    (hσ : Lefschetz.IsFrobPt Fq[X][X] (FractionRing Fq[X][X]) (Fr.fr (e * m)) u σ) :
    ∀ α ∈ ((F0inf F σ⁻¹).map (ι.comp (algebraMap O E))).charpoly.roots,
      ‖α‖ ^ 2 = (Fintype.card Fq : ℝ) ^ m := by
  sorry
