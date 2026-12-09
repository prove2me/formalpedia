-- Prove2me | Theorems.hex_ca.hex_a2.Thm_RamanujanPetersson_JLine_geomFrobH2c_onesClass_eq_smul_and_ne_zero_jLine
-- name    : RamanujanPetersson.JLine.geomFrobH2c_onesClass_eq_smul_and_ne_zero_jLine
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:32:52.682481+00:00
-- url     : https://prove2.me/theorems/caa2e17d-cc0d-5196-9cf1-17afed671245
-- title:
--   On the $j$-line over $\mathbb{F}_p$, the all-ones class in $H^2_c$ of the weight-2 level-$M$ system $W_{(2,M)}$ is a geometric Frobenius eigenvector with eigenvalue $p$
-- statement:
--   Let $p$ be a prime, let $A_j = \mathbb{F}_p[j][1/(j(j-1728))]$ (the localization of the polynomial ring $\mathbb{F}_p[j]$ away from $j(j-1728)$), so that $U_j = \operatorname{Spec} A_j$ is the $j$-line with $j = 0$ and $j = 1728$ removed, and let $K = \mathbb{F}_p(j)$ be its fraction field. Let $E_j$ be the elliptic curve over $A_j$ with $j$-invariant $j$ given by Mathlib's model `WeierstrassCurve.ofJNe0Or1728 j`, i.e. $Y^2 + (j-1728)XY = X^3 - 36(j-1728)^3X - (j-1728)^5$. Let $\ell \neq p$ be a prime, $M \ge 3$ an integer prime to $p$, $n \ge 0$, and $\Lambda_n = \mathbb{Z}/\ell^n$.
--
--   *Fundamental groups.* Let $K_U \subseteq \overline{K}$ be the compositum of all finite Galois subextensions $L/K$ of $\overline{K}$ that are unramified over $A_j$ (every inertia group of $\operatorname{Gal}(L/K)$ at every prime of the integral closure of $A_j$ in $L$ is trivial), $\pi_1(U_j) = \operatorname{Gal}(K_U/K)$, and $\pi_1^{\mathrm{geo}} \subseteq \pi_1(U_j)$ the subgroup of automorphisms fixing every constant, i.e. every $x \in K_U$ with $x^{p^m} = x$ for some $m \ge 1$.
--
--   *The system $W_{(2,M)}$.* Let $P_M$ be the set of points of exact order $M$ of $E_j(\overline{K})$, with its action of $\operatorname{Gal}(\overline{K}/K)$; as $M \ge 3$, $P \mapsto -P$ is a free involution, and $R \subseteq P_M$ is the set of representatives of $P_M/\pm$ consisting of the $P$ that precede $-P$ in a fixed enumeration of the finite set $P_M$. The library's system $W_{(k,M)}$ has, at level $n$, the representation of $\operatorname{Gal}(\overline{K}/K)$ on $\Lambda_n^{R \times \{0,\dots,k-2\}}$ (re-enumerated as $\Lambda_n^r$) given by the Kronecker product of the signed permutation matrix $S_\varepsilon(\sigma)$, with $\varepsilon = (-1)^k$ and $S_\varepsilon(\sigma)_{Q,P} = 1$ if $\sigma P = Q$, $= \varepsilon$ if $\sigma P = -Q$, and $= 0$ otherwise, with $\operatorname{Sym}^{k-2}$ of the contragredient of the action of $\sigma$ on $E_j[\ell^n]$. For $k = 2$ (used here) $\varepsilon = 1$ and $\operatorname{Sym}^0$ is trivial, so $W_{(2,M)}$ at level $n$ is the permutation module $\Lambda_n[P_M/\pm]$: $\sigma$ maps the basis vector $e_P$ to $e_Q$, where $\sigma P = \pm Q$. This representation factors through $\operatorname{Gal}(K(E_j[M\ell^n])/K)$, and $K(E_j[M\ell^n]) \subseteq K_U$, so it defines a representation $\rho_n$ of $\pi_1(U_j)$ on $\Lambda_n^r$ through the restriction map $\pi_1(U_j) \to \operatorname{Gal}(K(E_j[M\ell^n])/K)$.
--
--   *Cohomology.* $H^2_c(U_j \otimes \overline{\mathbb{F}}_p, W_{(2,M)})$ at level $n$ is the module of coinvariants $(\Lambda_n^r)_{\pi_1^{\mathrm{geo}}}$ of $\rho_n$ restricted to $\pi_1^{\mathrm{geo}}$, and the geometric Frobenius attached to $\varphi \in \pi_1(U_j)$ is $F_\varphi = p \cdot \rho_n(\varphi^{-1})$ on it (well defined because $\pi_1^{\mathrm{geo}}$ is normal; the factor $p$ is the Tate twist $(-1)$). Let $\mathbf{1} \in H^2_c$ be the class of the all-ones vector $(1, \dots, 1)$. Then for every $\varphi \in \pi_1(U_j)$
--
--   $$F_\varphi(\mathbf{1}) = p \cdot \mathbf{1},$$
--
--   and $\mathbf{1} \neq 0$ whenever $\ell^n \nmid \#(P_M/\pm)$. So $H^2_c(U_j \otimes \overline{\mathbb{F}}_p, W_{(2,M)})$ contains a nonzero geometric Frobenius eigenvector with eigenvalue $p$, the class behind the lower bound $\dim H^2_c \ge 1$ in the weight-2 case of Deligne's argument for the Ramanujan-Petersson conjecture.
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_JLine_003`, whose import closure is a library on elliptic curves, Galois covers and Galois systems built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects in the statement are: `Aj p` = `Localization.Away (X * (X - C 1728) : (ZMod p)[X])`, `Kj p` = `RatFunc (ZMod p)` (with the algebra `Aj p → Kj p` induced by the localization), `Ej p` = `WeierstrassCurve.ofJNe0Or1728 (jA p)` with `jA p` the image of `X` in `Aj p`; `isUnit_natCast p N hN : IsUnit (N : Aj p)` for `(N : ZMod p) ≠ 0`. `Pi1 A K` = `maxUnram A K ≃ₐ[K] maxUnram A K`, where `maxUnram A K : IntermediateField K (AlgebraicClosure K)` is the supremum of the finite Galois subextensions all of whose inertia groups (`Ideal.inertia` at the primes of `integralClosure A L`) are trivial. `pmPtM K W hM hM3 : PmSystem (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (PtM K W M)` is the `±`-system on `PtM K W M = {P : (W.baseChange (AlgebraicClosure K)).toAffine.Point // addOrderOf P = M}` with the Galois action `Point.map` and involution `P ↦ -P`; its field `.R` is the set of representatives described above (`PmSystem.ofInv`). `Wsys K W hl hM hM3 k : GalSys A K (CoeffTower.zl l) r (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)` has level fields `L n = GoodRed.torsField K W (M * l ^ n)` (the field generated by the coordinates of the `M ℓ^n`-torsion points), restriction maps to `Gal(L n / K)`, and level-`n` matrices `(pmPtM K W hM hM3).indGL ((-1) ^ k) (gK K W hl k n)` (the signed induced matrices; `gK` = `SymTrace.symRep (k - 2)` of the contragredient of the level-`n` Tate matrix `levelK`). `CoeffTower.zl l` is the tower `ZMod (l ^ n)` with limit `ℤ_[l]`, so `(CoeffTower.zl l).Λ n = ZMod (l ^ n)`. `GalSys.pi1Rep n : Representation (ZMod (l ^ n)) (Pi1 A K) (Fin r → ZMod (l ^ n))` is `g ↦ Matrix.toLin'` of the descended level-`n` matrix of the restriction of `g` to `L n`. `geomFrobH2c q ρ φ` is the endomorphism `x ↦ q • ρ(φ⁻¹) x` of `curveH2c q ρ = Representation.Coinvariants (ρ.comp (pi1geo A K q).subtype)` (Mathlib's coinvariants), where `pi1geo A K q` is the subgroup of `Pi1 A K` fixing every `x` with `x ^ q ^ m = x` for some `m > 0`. `onesClass K W hl hM hM3 q n = Representation.Coinvariants.mk _ (fun _ => 1)`. The hypotheses `hl : (l : ZMod p) ≠ 0` and `hM : (M : ZMod p) ≠ 0` say $\ell \ne p$ and $p \nmid M$. The statement is not vacuous: for $p = 5$, $\ell = 7$, $M = 4$, $n = 1$ all hypotheses hold, and $\#(P_4/\pm) = 12/2 = 6$ is not divisible by $7$, so the class $\mathbf{1}$ is nonzero.
-- source:
--   P. Deligne, Formes modulaires et représentations l-adiques, Sém. Bourbaki 355 (1969), and La conjecture de Weil I, Publ. Math. IHÉS 43 (1974) (the sheaves W_(k,M) on the j-line and H^2_c of a lisse sheaf on a curve as Tate-twisted coinvariants); lemma JLine (S4i) of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_8f.hex_99.Def_RPLib_FX_JLine_003
set_option autoImplicit false

open RamanujanPetersson RamanujanPetersson.CurveCoh RamanujanPetersson.JLine

theorem RamanujanPetersson.JLine.geomFrobH2c_onesClass_eq_smul_and_ne_zero_jLine
    (p : ℕ) [Fact p.Prime] {l : ℕ} [Fact l.Prime] {M : ℕ} [NeZero M]
    (hl : (l : ZMod p) ≠ 0) (hM : (M : ZMod p) ≠ 0) (hM3 : 3 ≤ M) (n : ℕ) (φ : Pi1 (Aj p) (Kj p)) :
    geomFrobH2c p ((Wsys (Kj p) (Ej p) (isUnit_natCast p l hl) (isUnit_natCast p M hM) hM3 2).pi1Rep n) φ
        (onesClass (Kj p) (Ej p) (isUnit_natCast p l hl) (isUnit_natCast p M hM) hM3 p n) =
      (p : (CoeffTower.zl l).Λ n) •
        onesClass (Kj p) (Ej p) (isUnit_natCast p l hl) (isUnit_natCast p M hM) hM3 p n ∧
    (¬ l ^ n ∣ Fintype.card (pmPtM (Kj p) (Ej p) (isUnit_natCast p M hM) hM3).R →
      onesClass (Kj p) (Ej p) (isUnit_natCast p l hl) (isUnit_natCast p M hM) hM3 p n ≠ 0) := by
  sorry
