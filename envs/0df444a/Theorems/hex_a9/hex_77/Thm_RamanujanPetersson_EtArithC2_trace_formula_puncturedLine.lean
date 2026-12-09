-- Prove2me | Theorems.hex_a9.hex_77.Thm_RamanujanPetersson_EtArithC2_trace_formula_puncturedLine
-- name    : RamanujanPetersson.EtArithC2.trace_formula_puncturedLine
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T22:29:11.64959+00:00
-- url     : https://prove2.me/theorems/a9776765-78a6-51e0-8b65-165e50e8480a
-- title:
--   Grothendieck-Lefschetz trace formula for lisse Weil sheaves on a punctured affine line over a finite field, on the compactly supported cochain complex of $\pi_1$
-- statement:
--   Let $p$ be a prime, $\mathbb F_q$ a finite field with $q = p^e$ elements ($e \ge 1$), $g \in \mathbb F_q[T]$ a nonzero polynomial, $K$ an algebraically closed field that is algebraic over $\mathbb F_q$, $\bar g \in K[T]$ the image of $g$, and $U = \operatorname{Spec} A$ with $A = K[T]_{\bar g}$, so that $U = \mathbb A^1_K \setminus Z(\bar g)$; let $F_K$ be a fraction field of $A$. Let $\ell \ne p$ be a prime, $N \ge 1$, and $\Lambda$ a finite local commutative ring whose maximal ideal is principal, which is a $\mathbb Z/\ell^N$-algebra that is free (of finite rank) as a $\mathbb Z/\ell^N$-module.
--
--   *Fundamental groups.* For a Noetherian integrally closed domain $R$ with fraction field $L$, let $L_U \subseteq \bar L$ be the compositum of the finite Galois extensions $L'/L$ inside an algebraic closure $\bar L$ in which every prime of the integral closure of $R$ in $L'$ has trivial inertia group, and $\pi_1(R) = \operatorname{Gal}(L_U/L)$ (Krull topology). Let $F_g$ be the field $\mathbb F_q(T)$, viewed as an extension of $\mathbb F_q(x)$ through $x \mapsto T + 1/g$, and $R_g$ the integral closure of $\mathbb F_q[x]$ in $F_g$; then $\operatorname{Spec} R_g = \mathbb A^1_{\mathbb F_q} \setminus Z(g)$ is an $\mathbb F_q$-model of $U$. An element $c$ of $(F_g)_U$ is a constant if $c^{q^n} = c$ for some $n > 0$; $\pi_1^{\mathrm{geo}} \subseteq \pi_1(R_g)$ is the subgroup fixing all constants, and $\varphi \in \pi_1(R_g)$ is a Frobenius lift if $\varphi(c) = c^q$ for every constant $c$. Fix a Frobenius lift $\varphi$. Through the library's field isomorphism $\iota\colon (F_K)_U \cong (F_g)_U$ (it identifies $K$ with the constants of $(F_g)_U$ and matches $\pi_1(A)$ with $\pi_1^{\mathrm{geo}}$), put $\tilde\sigma = \iota^{-1} \varphi \iota$, an automorphism of $(F_K)_U$.
--
--   *Weil sheaf.* Let $\tau_A$ be a ring automorphism of $A$ and $\tau_K$ one of $F_K$ with $\tau_K|_A = \tau_A$ and $\tilde\sigma|_{F_K} = \tau_K$, and $\sigma = \operatorname{Spec}(\tau_A)$, an automorphism of $U$. Let $G$ be a lisse étale sheaf of $\Lambda$-modules on $U$ (étale locally isomorphic to a constant sheaf with finitely generated value) with a Weil structure $\varphi_G\colon \sigma^* G \cong G$, whose generic stalk $M = G_{\bar\eta}$ is free of finite rank over $\Lambda$. Its arithmetic monodromy representation $\rho\colon \pi_1(R_g) \to \operatorname{GL}_\Lambda(M)$ is the unique homomorphism with open kernel that restricts, along $\pi_1(A) \cong \pi_1^{\mathrm{geo}}$, to the geometric monodromy of $G$ and sends $\varphi$ to the Frobenius $\Phi_\eta$ of $M$ induced by $\varphi_G$ and $\tilde\sigma$.
--
--   *Points.* Let $\tau_k$ be the automorphism $z \mapsto z^q$ of $K$ and assume $\tau_A(P) = P^{\tau_k}$ (coefficientwise) for $P \in K[T]$. For $m \ge 1$ and $a \in K$ with $\tau_k^m(a) = a$ (that is, $a \in \mathbb F_{q^m}$) and $\bar g(a) \ne 0$, let $x_a\colon \operatorname{Spec} K \to U$ be the $K$-point $T \mapsto a$. With $\operatorname{mv}(s) = \sigma^{-1} \circ s \circ \operatorname{Spec}(\tau_k)$ and $x_j = \operatorname{mv}^j(x_a)$ we have $x_m = x_a$; the arithmetic Frobenius of $G$ at $x_a$ is the composite of the $m$ stalk transports $G_{\bar x_j} \to (\sigma^* G)_{\bar x_{j+1}} \xrightarrow{\varphi_G} G_{\bar x_{j+1}}$, and the geometric Frobenius $\operatorname{Frob}_a$ is its inverse, an automorphism of the stalk $G_{\bar a} = G_{\bar x_a}$.
--
--   *Cone complex.* Let $\Gamma = \pi_1^{\mathrm{geo}}$. Let $R_\infty$ be the integral closure in $F_g$ of the valuation ring of $\mathbb F_q(x)$ at $x = \infty$ and $\tilde R_\infty$ its integral closure in $(F_g)_U$. The geometric boundary $S$ (the points of $\mathbb P^1 \setminus U$ over $\bar{\mathbb F}_q$) is the set of $\Gamma$-orbits of nonzero prime ideals of $\tilde R_\infty$, assumed given as a finite type; for $s \in S$ fix a representative $P_s$ and let $I_s = \{\gamma \in \pi_1(R_g) : \gamma(b) - b \in P_s \text{ for all } b \in \tilde R_\infty\}$ be its inertia group. For a closed subgroup $\Delta$ let $Z^1(\Delta; M)$ be the locally constant inhomogeneous $1$-cocycles $\Delta \to M$. The cone complex of $\rho$ (whose cohomology is the compactly supported cohomology $H^i_c(U, G)$ in the fundamental-group model) has the terms
--   $$K^0 = M, \qquad K^1 = Z^1(\Gamma; M) \times M^S, \qquad K^2 = \prod_{s \in S} Z^1(\Gamma \cap I_s; M).$$
--   For $\psi = \varphi^{-1}$ choose, for each $s$, $t(s) \in S$ and $h_s \in \Gamma$ with $\psi^{-1} P_s = h_s P_{t(s)}$. The Frobenius acts on the cone complex by $F_0 = \rho(\psi)$ on $K^0$, by
--   $$F_1(c, b) = \big(\gamma \mapsto \rho(\psi)\, c(\psi^{-1} \gamma \psi),\ s \mapsto \rho(\psi)\,(\rho(h_s)\, b_{t(s)} - c(h_s))\big)$$
--   on $K^1$ and by $F_2(e)_s = \big(\gamma \mapsto \rho(\psi h_s)\, e_{t(s)}((\psi h_s)^{-1} \gamma\, \psi h_s)\big)$ on $K^2$.
--
--   Then for every $m \ge 1$, in $\Lambda$,
--   $$\operatorname{Tr}(F_0^m \mid K^0) - \operatorname{Tr}(F_1^m \mid K^1) + \operatorname{Tr}(F_2^m \mid K^2) = \sum_{a \in U(\mathbb F_{q^m})} \operatorname{Tr}(\operatorname{Frob}_a \mid G_{\bar a}).$$
--
--   This is the Grothendieck-Lefschetz trace formula $\sum_{a \in U(\mathbb F_{q^m})} \operatorname{Tr}(\operatorname{Frob}_a \mid G_{\bar a}) = \sum_i (-1)^i \operatorname{Tr}(F^m \mid H^i_c(U, G))$ for a lisse Weil sheaf on a punctured affine line, at the level of the cochain complex (no freeness of the cohomology groups is assumed).
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_EtArithC2_017`, whose import closure is a library of étale sheaf theory, Galois theory of function fields and group cohomology built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The type `k` is $\mathbb F_q$ (`Fintype`, `CharP k p`, `hq : Fintype.card k = p ^ e`, `he : 0 < e`); `DecidableEq (RatFunc k)` and the `Fintype`/`DecidableEq` instances on the boundary type are technical; `[IsDomain (AK K g)] [IsIntegrallyClosed (AK K g)] [IsNoetherianRing (AK K g)]` hold for $g \ne 0$. Library names: `AK K g = Localization.Away (g.map (algebraMap k K))` ($= A$); `Fg k g` is a type synonym of `RatFunc k` with `Algebra (RatFunc k) (Fg k g)` given by $x \mapsto T + 1/g$ ($= F_g$); `Rfin k F = FunctionField.ringOfIntegers k F` ($= R_g$) and `Rinf k F = integralClosure (Oinf k) F` with `Oinf k` the valuation subring of `RatFunc.inftyValuation k`; `maxUnram R L` is the supremum in `IntermediateField L (AlgebraicClosure L)` of the finite Galois subextensions all of whose inertia groups at primes of `integralClosure R L'` are `⊥`, and `Pi1 R L = maxUnram R L ≃ₐ[L] maxUnram R L`; `CurveCoh.IsFrobLift R L q φ = ∀ x, IsConst q x → φ x = x ^ q` with `IsConst q x = ∃ n, 0 < n ∧ x ^ q ^ n = x`, and `pi1geo R L q` is the subgroup fixing every `x` with `IsConst q x`; `sigTU p hg K FK φ` $= \tilde\sigma$; `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `pull f Λ` = pull-back of étale sheaves; `EtArithA.specAut τ` = `Spec.map τ` as an isomorphism and `EtArithA.sigK τk = specAut τk`; `IsLisse Λ G` = every point has an étale neighbourhood `V` with `(pull V.hom Λ).obj G` isomorphic to a constant sheaf with a `Module.Finite` value; `stalk Λ G (genPt A)` = the stalk at the generic point (a geometric point over a separable closure of the fraction field) $= M$; `rhoRU p hg K FK φ hφ τA τK hs hτ Λ G φG hG` $= \rho$ as a `Representation Λ (Pi1 (Rfin k (Fg k g)) (Fg k g)) M` (characterised by the library lemmas `rhoRU_comp`, `rhoRU_Psi`, `isOpen_ker_rhoRU`). `bdryInf k F = bdryData (Rfin k F) F q (Rinf k F)`: its index type `BdryS (Rfin k F) F q (Rinf k F)` is the quotient of the nonzero prime ideals of `integralClosure (Rinf k F) (maxUnram (Rfin k F) F)` by `pi1geo`, with `P s = (Quotient.out s).1` and `(bdryInf k F).inertia s = (P s).inertia (Pi1 _ _)` (Mathlib's `Ideal.inertia`); `trueTau D ψ` and `trueH D ψ` are `Classical.choose`s with `ψ⁻¹ • P s = h s • P (τ s)` and `trueCompat` is the proof of the compatibility `BdryCompat`. `Z1 ρ Δ` is the submodule of `Δ → M` of `IsLocallyConstant` inhomogeneous cocycles; `PerfectCx.frob1` and `PerfectCx.frob2` are the maps $F_1$, $F_2$ above; `coneTr k F ρ ψ m = LinearMap.trace Λ M (ρ ψ ^ m) - LinearMap.trace Λ _ (frob1 … ^ m) + LinearMap.trace Λ _ (frob2 … ^ m)` with the boundary data `trueTau`, `trueH`, `trueCompat` of `bdryInf` (the library proves that the three modules are finite free over $\Lambda$ under these hypotheses, so these are the usual traces). On the point side, `ptU g a ha : Spec K ⟶ Spec A` is `Spec.map` of the evaluation $A \to K$ at $a$, `IsPtOver (EtArithA.sigK τk) σ m x = Function.IsPeriodicPt (movePt …) m x` with `movePt e σ s = e.hom ≫ s ≫ σ.inv`, `frobPtL τk σ ⟨G, φG⟩ m x h` is the inverse of the composite of the `m` Weil stalk transports (the arithmetic Frobenius `arithPtL`), acting on the stalk `((EtArithA.kPt x).stalkF Λ).obj G`, and `ptTrU K τA Λ G φG τk m a` is its `LinearMap.trace` when $\bar g(a) \ne 0$ and $x_a$ is `IsPtOver` for `m` (and $0$ otherwise). The finset `T` with `hT` is $U(\mathbb F_{q^m}) = \{a \in K : \tau_k^m(a) = a,\ \bar g(a) \ne 0\}$. The hypotheses are satisfiable: Frobenius lifts exist, for every Frobenius lift the library constructs $\tau_A$, $\tau_K$ with both compatibilities and $\tau_A$ coefficientwise $z \mapsto z^q$ (`EtArithC1.sigTU_hs`), the boundary type is finite (`CP4a.finite_bdryS`), $\Lambda = \mathbb Z/\ell$ qualifies, and the constant sheaf $\Lambda$ with its canonical Weil structure is lisse with free generic stalk; so the statement is not vacuous.
-- source:
--   A. Grothendieck, Formule de Lefschetz et rationalité des fonctions L, Séminaire Bourbaki 279 (1964); P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport and Fonctions L modulo l^n et modulo p; SGA 4, Exposé XVII; SGA 1, Exposé V; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter II

import Mathlib
import Definitions.hex_97.hex_3f.Def_RPLib_FX_EtArithC2_017
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Polynomial
open RamanujanPetersson.CurveCoh RamanujanPetersson.CP4a RamanujanPetersson.Places
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtPi1Punct
  RamanujanPetersson.EtArithC1 RamanujanPetersson.EtArithC2

theorem RamanujanPetersson.EtArithC2.trace_formula_puncturedLine
    (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p] [DecidableEq (RatFunc k)]
    {g : k[X]} (hg : g ≠ 0) (K : Type) [Field K] [IsAlgClosed K] [Algebra k K] [Algebra.IsAlgebraic k K]
    (FK : Type) [Field FK] [Algebra (AK K g) FK] [IsFractionRing (AK K g) FK]
    [IsDomain (AK K g)] [IsIntegrallyClosed (AK K g)] [IsNoetherianRing (AK K g)]
    (φ : RamanujanPetersson.Pi1 (Rfin k (Fg k g)) (Fg k g)) (hφ : RamanujanPetersson.CurveCoh.IsFrobLift (Rfin k (Fg k g)) (Fg k g) (Fintype.card k) φ)
    (τA : AK K g ≃+* AK K g) (τK : FK ≃+* FK)
    (hs : ∀ c : FK, sigTU p hg K FK φ (algebraMap FK (RamanujanPetersson.maxUnram (AK K g) FK) c) =
      algebraMap FK (RamanujanPetersson.maxUnram (AK K g) FK) (τK c))
    (hτ : ∀ a : AK K g, τK (algebraMap (AK K g) FK a) = algebraMap (AK K g) FK (τA a))
    (Λ : Type) [CommRing Λ] [Finite Λ] (G : EtSh Λ (Spec (CommRingCat.of (AK K g))))
    (φG : (pull (RamanujanPetersson.EtArithA.specAut τA).hom Λ).obj G ≅ G) (hG : IsLisse Λ G) (τk : K ≃+* K)
    [Fintype (BdryS (Rfin k (Fg k g)) (Fg k g) (Fintype.card k) (Rinf k (Fg k g)))]
    [DecidableEq (BdryS (Rfin k (Fg k g)) (Fg k g) (Fintype.card k) (Rinf k (Fg k g)))]
    {e : ℕ} (hq : Fintype.card k = p ^ e) (he : 0 < e)
    (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card k) {N : ℕ} (hN : 0 < N) [IsLocalRing Λ]
    [Algebra (ZMod (l ^ N)) Λ] [Module.Free (ZMod (l ^ N)) Λ] [Module.Finite (ZMod (l ^ N)) Λ]
    {ϖ : Λ} (hϖ : IsLocalRing.maximalIdeal Λ = Ideal.span {ϖ})
    [Module.Free Λ (stalk Λ G (genPt (AK K g)))] [Module.Finite Λ (stalk Λ G (genPt (AK K g)))]
    (hτA : ∀ P : K[X], τA (algebraMap K[X] (AK K g) P) = algebraMap K[X] (AK K g) (P.map (τk : K →+* K)))
    (hτk : ∀ z, τk z = z ^ Fintype.card k) {m : ℕ} (hm : 0 < m)
    (T : Finset K) (hT : ∀ a, a ∈ T ↔ ((τk : K → K)^[m] a = a ∧ (g.map (algebraMap k K)).eval a ≠ 0)) :
    coneTr k (Fg k g) (rhoRU p hg K FK φ hφ τA τK hs hτ Λ G φG hG) φ⁻¹ m =
      ∑ a ∈ T, ptTrU K τA Λ G φG τk m a := by
  sorry
