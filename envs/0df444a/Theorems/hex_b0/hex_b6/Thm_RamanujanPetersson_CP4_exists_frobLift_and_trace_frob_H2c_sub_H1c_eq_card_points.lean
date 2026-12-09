-- Prove2me | Theorems.hex_b0.hex_b6.Thm_RamanujanPetersson_CP4_exists_frobLift_and_trace_frob_H2c_sub_H1c_eq_card_points
-- name    : RamanujanPetersson.CP4.exists_frobLift_and_trace_frob_H2c_sub_H1c_eq_card_points
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:52:19.492263+00:00
-- url     : https://prove2.me/theorems/b0b620a7-b47a-541b-9cda-2de0f5c850f9
-- title:
--   Lefschetz point count for an affine curve over $\mathbb F_q$: $\mathrm{Tr}(F^m \mid H^2_c) - \mathrm{Tr}(F^m \mid H^1_c) = \#U(\mathbb F_{q^m})$ in $\mathbb Z/\ell^n$
-- statement:
--   Let $\mathbb F_q$ be a finite field with $q$ elements and let $F/\mathbb F_q$ be a function field in one variable, given as a finite separable extension of $\mathbb F_q(x)$, whose full constant field (the algebraic closure of $\mathbb F_q$ in $F$) is $\mathbb F_q$. Let $R \subseteq F$ be the integral closure of $\mathbb F_q[x]$ in $F$, so that $U = \operatorname{Spec} R$ is a smooth, geometrically connected affine curve over $\mathbb F_q$, and let $\ell$ be a prime with $\ell \nmid q$, $n \ge 1$ and $\Lambda = \mathbb Z/\ell^n$.
--
--   *Fundamental groups.* Let $K_U \subseteq \bar F$ (an algebraic closure of $F$) be the maximal extension of $F$ unramified over $R$: the compositum of all finite Galois subextensions $L/F$ of $\bar F$ such that every inertia group of $\mathrm{Gal}(L/F)$ at a prime of the integral closure of $R$ in $L$ is trivial. Put $\pi_1(U) = \mathrm{Gal}(K_U/F)$ (with the Krull topology). An element $x \in K_U$ is a *constant* if $x^{q^k} = x$ for some $k \ge 1$; the geometric fundamental group $\pi_1^{\mathrm{geo}} \subseteq \pi_1(U)$ is the subgroup fixing every constant, and $\varphi \in \pi_1(U)$ is a *Frobenius lift* if $\varphi(x) = x^q$ for every constant $x$.
--
--   *Boundary.* Let $R_\infty$ be the integral closure in $F$ of the valuation ring of $\mathbb F_q(x)$ at $x = \infty$ and $\tilde R_\infty$ the integral closure of $R_\infty$ in $K_U$. The geometric boundary $S$ (the points of $\bar X \setminus \bar U$, where $X$ is the smooth projective model) is the set of $\pi_1^{\mathrm{geo}}$-orbits of nonzero prime ideals of $\tilde R_\infty$; it is finite. For each $s \in S$ fix a representative prime $P_s$ and let $I_s \subseteq \pi_1(U)$ be its inertia group, $I_s = \{\sigma : \sigma(b) - b \in P_s \text{ for all } b \in \tilde R_\infty\}$.
--
--   *Cohomology* (constant coefficients $\Lambda$ with trivial action, $\Gamma = \pi_1^{\mathrm{geo}}$):
--   - $H^2_c(\bar U, \Lambda) := \Lambda_\Gamma$, the coinvariants (here $= \Lambda$), and for $\varphi \in \pi_1(U)$ the geometric Frobenius $F_\varphi$ acts on it by $[v] \mapsto q\,[\varphi^{-1} v]$ (multiplication by $q$, i.e. $\Lambda(-1)$);
--   - $H^1_c(\bar U, \Lambda)$ is the relative (mapping cone) cohomology of $(\Gamma, \{I_s\}_{s \in S})$: pairs $(c, b)$ of a locally constant $1$-cocycle $c\colon \Gamma \to \Lambda$ and $b\colon S \to \Lambda$ with $c(g) = g\,b_s - b_s$ for $g \in \Gamma \cap I_s$, modulo the pairs $(g \mapsto g\,m - m,\ s \mapsto m)$, $m \in \Lambda$. For $\psi = \varphi^{-1}$ choose, for each $s$, $\tau(s) \in S$ and $h_s \in \Gamma$ with $\psi^{-1} P_s = h_s P_{\tau(s)}$; the geometric Frobenius $F_\varphi$ on $H^1_c$ is induced by $(c, b) \mapsto \big(g \mapsto \psi\, c(\psi^{-1} g \psi),\ s \mapsto \psi\,(h_s\, b_{\tau(s)} - c(h_s))\big)$.
--
--   Then:
--   1. $\pi_1(U)$ contains a Frobenius lift;
--   2. for every Frobenius lift $\varphi$, every $m \ge 1$ and every finite field $L \supseteq \mathbb F_q$ with $[L : \mathbb F_q] = m$,
--   $$
--   \mathrm{Tr}\big(F_\varphi^m \mid H^2_c(\bar U, \mathbb Z/\ell^n)\big) - \mathrm{Tr}\big(F_\varphi^m \mid H^1_c(\bar U, \mathbb Z/\ell^n)\big) = \#\mathrm{Hom}_{\mathbb F_q\text{-alg}}(R, L) = \#U(\mathbb F_{q^m}) \quad \text{in } \mathbb Z/\ell^n .
--   $$
--
--   This is the Grothendieck-Lefschetz trace formula $\#U(\mathbb F_{q^m}) = \sum_i (-1)^i \mathrm{Tr}(F^m \mid H^i_c(\bar U, \mathbb Z/\ell^n))$ for constant coefficients on a smooth affine curve ($H^0_c = 0$), with no hypothesis left on the curve.
--
--   **Formalization Note**: The statement imports the published Definitions files `Definitions.Def_RPLib_F2_008` and `Definitions.Def_RPLib_F2_086` of the flat Ramanujan-Petersson curve library (their import closures are `RPLib_F2_*`; all definitions and proofs there are sorry-free and use only the standard axioms). The hypotheses are Mathlib's `FunctionField Fq F` with `Algebra.IsSeparable (RatFunc Fq) F` and the scalar towers $\mathbb F_q \subseteq \mathbb F_q[X] \subseteq \mathbb F_q(X) \subseteq F$; `DecidableEq (RatFunc Fq)` is a technical instance; `hk : constField Fq F = ⊥` says that `Places.constField Fq F = algebraicClosure Fq F` is $\mathbb F_q$; `Fact l.Prime`, `0 < n` and `¬ l ∣ Fintype.card Fq` say that $\ell$ is a prime not dividing $q$ and $n \ge 1$. Library names: `Rfin Fq F = FunctionField.ringOfIntegers Fq F` ($= R$); `Rinf Fq F = integralClosure (Oinf Fq) F` with `Oinf Fq = (RatFunc.inftyValuation Fq).valuationSubring`; `maxUnram A K` is the supremum in `IntermediateField K (AlgebraicClosure K)` of the finite Galois subextensions all of whose inertia groups `Q.inertia (L ≃ₐ[K] L)` (primes `Q` of `integralClosure A L`) are `⊥`; `Pi1 A K = maxUnram A K ≃ₐ[K] maxUnram A K`; `IsConst q x := ∃ n, 0 < n ∧ x ^ q ^ n = x`; `IsFrobLift A K q φ := ∀ x, IsConst q x → φ x = x ^ q`; `pi1geo A K q` is the subgroup of `Pi1 A K` fixing every `x` with `IsConst q x`; `triv K E N = Representation.trivial (ZMod N) (E ≃ₐ[K] E) (ZMod N)`. `curveH2c q ρ = Representation.Coinvariants (ρ.comp (pi1geo A K q).subtype)` and `geomFrobH2c q ρ φ = frobH2c ρ (pi1geo A K q) φ⁻¹ (q : ZMod N)`, the map `Coinvariants.mk v ↦ q • Coinvariants.mk (ρ φ⁻¹ v)`. `bdryInf Fq F = bdryData (Rfin Fq F) F q (Rinf Fq F)`: its index type `BdryS (Rfin Fq F) F q (Rinf Fq F)` is the quotient of the nonzero prime ideals of `proChart = integralClosure (Rinf Fq F) (maxUnram (Rfin Fq F) F)` by the action of `pi1geo`, with `P s = (Quotient.out s).1`, and `(bdryInf Fq F).inertia s = (P s).inertia (Pi1 _ _)` (Mathlib's `Ideal.inertia`). `curveH1c q ρ D = H1c ρ (pi1geo A K q) D.inertia` is the quotient of `Z1c` (pairs `(c, b) : (Γ → M) × (S → M)` with `c` an `IsLocallyConstant` inhomogeneous cocycle and `c g = ρ g (b s) - b s` for `g ∈ I s`) by `B1c` (the pairs `(g ↦ ρ g m - m, s ↦ m)`), and `frobH1c ρ Γ I ψ τ h hI` is the map induced by `twistc ρ Γ ψ τ h (c, b) = (g ↦ ρ ψ (c (ψ⁻¹ g ψ)), s ↦ ρ ψ (ρ (h s) (b (τ s)) - c (h s)))`; `trueTau D ψ` and `trueH D ψ` are `Classical.choose`s with `ψ⁻¹ • P s = h s • P (τ s)` and `trueCompat` is the proof that they satisfy the compatibility `BdryCompat` (conjugation by `ψ` maps inertia to inertia). `LinearMap.trace` is Mathlib's trace (both modules are finite free over `ZMod (l ^ n)` here), and `Nat.card (Rfin Fq F →ₐ[Fq] L)` counts the $L$-points of $U$. The statement is not vacuous: the hypotheses hold e.g. for $F = \mathbb F_q(x)$ and any prime $\ell \nmid q$, and part 1 provides the Frobenius lifts that part 2 is about.
-- source:
--   A. Grothendieck, Formule de Lefschetz et rationalité des fonctions L, Séminaire Bourbaki 279 (1964); P. Deligne, Rapport sur la formule des traces, SGA 4 1/2, LNM 569, Springer 1977; J. S. Milne, Étale Cohomology, Princeton 1980, Ch. VI §13; checkpoint CP4 (S4-CP4a with Core B discharged) of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_1a.hex_ab.Def_RPLib_F2_008
import Definitions.hex_52.hex_cc.Def_RPLib_F2_086
set_option autoImplicit false

open scoped Polynomial
open RamanujanPetersson.Places RamanujanPetersson.GalCover RamanujanPetersson.CurveCoh RamanujanPetersson.Kummer
  RamanujanPetersson.CP4a

theorem RamanujanPetersson.CP4.exists_frobLift_and_trace_frob_H2c_sub_H1c_eq_card_points
    (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
    (F : Type) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
    [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
    [Algebra.IsSeparable (RatFunc Fq) F]
    (hk : constField Fq F = ⊥) (l n : ℕ) [Fact l.Prime] (hn : 0 < n) (hlq : ¬ l ∣ Fintype.card Fq) :
    (∃ φ : Pi1 (Rfin Fq F) F, IsFrobLift (Rfin Fq F) F (Fintype.card Fq) φ) ∧
    ∀ φ : Pi1 (Rfin Fq F) F, IsFrobLift (Rfin Fq F) F (Fintype.card Fq) φ →
      ∀ m : ℕ, 1 ≤ m → ∀ (L : Type) [Field L] [Algebra Fq L] [Finite L], Module.finrank Fq L = m →
      LinearMap.trace (ZMod (l ^ n))
          (curveH2c (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) (l ^ n)))
          (geomFrobH2c (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) (l ^ n)) φ ^ m) -
        LinearMap.trace (ZMod (l ^ n))
          (curveH1c (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) (l ^ n)) (bdryInf Fq F))
          (frobH1c (triv F (maxUnram (Rfin Fq F) F) (l ^ n)) (pi1geo (Rfin Fq F) F (Fintype.card Fq))
            (bdryInf Fq F).inertia φ⁻¹ (trueTau (bdryInf Fq F) φ⁻¹) (trueH (bdryInf Fq F) φ⁻¹)
            (trueCompat (bdryInf Fq F) φ⁻¹) ^ m) =
        (Nat.card (Rfin Fq F →ₐ[Fq] L) : ZMod (l ^ n)) := by
  sorry
