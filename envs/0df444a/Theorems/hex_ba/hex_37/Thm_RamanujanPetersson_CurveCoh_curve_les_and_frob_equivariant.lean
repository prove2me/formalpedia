-- Prove2me | Theorems.hex_ba.hex_37.Thm_RamanujanPetersson_CurveCoh_curve_les_and_frob_equivariant
-- name    : RamanujanPetersson.CurveCoh.curve_les_and_frob_equivariant
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:40:59.071256+00:00
-- url     : https://prove2.me/theorems/ba37891b-0a32-5c1c-8c5a-017c1340a61b
-- title:
--   Compactly supported cohomology of a curve in the $\pi_1$ model: the exact sequence $0 \to H^0 \to \bigoplus_s M^{I_s} \to H^1_c \to H^1_{\mathrm{par}} \to 0$ and its $\pi_1(U)$-equivariance
-- statement:
--   Let $A$ be a commutative ring with an algebra map to a field $K$ (for a curve: $U = \operatorname{Spec} A$ with function field $K$) and let $q$ be a natural number. Let $K_U \subseteq \overline{K}$ be the compositum of all finite Galois subextensions $L/K$ of $\overline{K}$ that are unramified over $A$ (every inertia group of $\operatorname{Gal}(L/K)$ at every prime of the integral closure of $A$ in $L$ is trivial), let $\pi_1(U) = \operatorname{Gal}(K_U/K)$ with its Krull topology, and let $\Gamma = \pi_1^{\mathrm{geo}} \subseteq \pi_1(U)$ be the (normal) subgroup of the automorphisms fixing every constant, i.e. every $x \in K_U$ with $x^{q^n} = x$ for some $n \ge 1$.
--
--   *Boundary.* Let $R_0$ be a commutative ring with compatible algebra maps $R_0 \to K \to K_U$ (a chart of the boundary, e.g. $R_0 = \mathcal{O}_\infty$) and let $\widetilde{R}_0$ be the integral closure of $R_0$ in $K_U$, on which $\pi_1(U)$ acts. Boundary data $D$ indexed by a nonempty type $S$ consist of a $\pi_1(U)$-stable set $B$ of ideals of $\widetilde{R}_0$ and ideals $P_s \in B$ ($s \in S$) such that every $Q \in B$ equals $g P_s$ for some $s \in S$ and $g \in \Gamma$, and $P_t = g P_s$ with $g \in \Gamma$ forces $s = t$ (so the $P_s$ represent the $\Gamma$-orbits on $B$, the geometric boundary points). Let $I_s \subseteq \pi_1(U)$ be the inertia group of $P_s$: the $\sigma$ with $\sigma(x) - x \in P_s$ for every $x \in \widetilde{R}_0$.
--
--   *Cohomology.* Let $\Lambda$ be a commutative ring and $\rho$ a $\Lambda$-linear representation of $\pi_1(U)$ on a $\Lambda$-module $M$; write $g\,m = \rho(g)m$. Cochains are locally constant (continuous for discrete $M$). Set $H^0 = M^\Gamma$. Let $Z^1$ be the locally constant $c : \Gamma \to M$ with $c(gh) = c(g) + g\,c(h)$, $B^1 \subseteq Z^1$ the maps $g \mapsto g\,m - m$, and $H^1 = Z^1/B^1$. Let $\bigoplus_s M^{I_s}$ be the module of $b : S \to M$ with $g\,b_s = b_s$ for all $s$ and all $g \in \Gamma \cap I_s$. Let $H^1_c$ be the first cohomology of the cone of restriction $C^\bullet(\Gamma, M) \to \prod_s C^\bullet(\Gamma \cap I_s, M)$: the pairs $(c, b)$ with $c \in Z^1$, $b : S \to M$ and $c(g) = g\,b_s - b_s$ for all $s$ and $g \in \Gamma \cap I_s$, modulo the pairs $(g \mapsto g\,m - m, (m)_{s \in S})$, $m \in M$. Let $H^1_{\mathrm{par}} \subseteq H^1$ be the classes of the cocycles $c$ that are coboundaries on every $\Gamma \cap I_s$ (for each $s$ there is $b$ with $c(g) = g\,b - b$ for $g \in \Gamma \cap I_s$). The maps are $\delta_0 : H^0 \to \bigoplus_s M^{I_s}$, $m \mapsto (m)_s$; $\delta_1 : \bigoplus_s M^{I_s} \to H^1_c$, $b \mapsto [(0, b)]$; and $\pi : H^1_c \to H^1$, $[(c, b)] \mapsto [c]$.
--
--   *Action of $\pi_1(U)$.* Let $\psi \in \pi_1(U)$, $\tau : S \to S$ and $h : S \to \Gamma$ satisfy the boundary compatibility $h_s^{-1}(\psi^{-1} g \psi) h_s \in I_{\tau(s)}$ for all $s$ and $g \in \Gamma \cap I_s$ (such $\tau, h$ exist for every $\psi$). Define $T_\psi$ by $m \mapsto \psi\,m$ on $H^0$; $[c] \mapsto [g \mapsto \psi\,c(\psi^{-1} g \psi)]$ on $H^1$; $b \mapsto (\psi\,h_s\,b_{\tau(s)})_s$ on $\bigoplus_s M^{I_s}$; and $[(c, b)] \mapsto [(g \mapsto \psi\,c(\psi^{-1} g \psi),\ (\psi\,(h_s\,b_{\tau(s)} - c(h_s)))_s)]$ on $H^1_c$. For an arithmetic Frobenius lift $\varphi$ ($\varphi(x) = x^q$ on constants), $T_{\varphi^{-1}}$ is the geometric Frobenius.
--
--   Then (1) the sequence $$0 \to H^0 \xrightarrow{\delta_0} \bigoplus_{s} M^{I_s} \xrightarrow{\delta_1} H^1_c \xrightarrow{\pi} H^1_{\mathrm{par}} \to 0$$ is exact: $\delta_0$ is injective, $\ker \delta_1 = \operatorname{im} \delta_0$, $\ker \pi = \operatorname{im} \delta_1$, and the image of $\pi$ is exactly $H^1_{\mathrm{par}}$; and (2) $T_\psi$ commutes with $\delta_0$, $\delta_1$ and $\pi$: $T_\psi \delta_0 = \delta_0 T_\psi$, $T_\psi \delta_1 = \delta_1 T_\psi$ and $\pi T_\psi = T_\psi \pi$.
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_S4_CurveCohCurve`, whose import closure is a library on Galois covers, places of function fields and curve cohomology built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects in the statement are: `maxUnram A K : IntermediateField K (AlgebraicClosure K)`, the supremum of the finite Galois subextensions all of whose inertia groups (`Ideal.inertia` at the primes of `integralClosure A L`) are trivial; `Pi1 A K = maxUnram A K ≃ₐ[K] maxUnram A K`; `pi1geo A K q`, the subgroup of the `σ` with `σ x = x` whenever `x ^ q ^ n = x` for some `n > 0`; `BdryData A K q R0 S`, the structure with fields `B`, `B_smul`, `P`, `mem`, `cover`, `disj` described above (ideals of `integralClosure R0 (maxUnram A K)`, Mathlib's pointwise action `σ • Q`), and `D.inertia s = (D.P s).inertia (Pi1 A K)`. For `Γ = pi1geo A K q` and `I = D.inertia`: `H0 ρ Γ = Representation.invariants (ρ.comp Γ.subtype)`; `Z1`, `B1`, `H1 = Z1 ⧸ B1` (as a quotient of the submodule `Z1` of `Γ → M`); `bdryInv ρ Γ I ⊆ S → M`; `Z1c`, `B1c ⊆ (Γ → M) × (S → M)` and `H1c = Z1c ⧸ B1c`; `H1par ρ Γ I`, the image in `H1` of the cocycles that are coboundaries on each `I s`; `h0ToBdry`, `bdryToH1c`, `h1cToH1` the maps $\delta_0$, $\delta_1$, $\pi$. `BdryCompat Γ I ψ τ h` is the boundary compatibility above, and `frobH0 ρ Γ ψ`, `frobH1 ρ Γ ψ`, `frobBdry ρ Γ I ψ τ h hτ`, `frobH1c ρ Γ I ψ τ h hτ` are the operators $T_\psi$. `Function.Exact f g` is Mathlib's `Set.range f = {y | g y = 0}`. The hypotheses are satisfiable for every $A$, $K$, $R_0$, $q$: the nonzero primes of $\widetilde{R}_0$ form a $\pi_1(U)$-stable set, and representatives of its $\Gamma$-orbits give boundary data (for $R_0 = \mathcal{O}_\infty$ these are the points at infinity); even $B = \{0\}$ with $S$ a point gives boundary data; and for every $\psi$ a compatible $(\tau, h)$ exists (library lemma `BdryData.exists_compat`). The conclusion is a statement about every representation, e.g. the trivial representation on $\Lambda$, where $H^0 = \Lambda$.
-- source:
--   Compactly supported cohomology of an affine curve as the cohomology of the cone of restriction to the boundary inertia groups (P. Deligne, SGA 4 1/2, Rapport; J. S. Milne, Etale Cohomology, 1980, III and V); lemma CurveCoh (S4) of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_6d.hex_de.Def_RPLib_S4_CurveCohCurve
set_option autoImplicit false

open RamanujanPetersson RamanujanPetersson.CurveCoh

theorem RamanujanPetersson.CurveCoh.curve_les_and_frob_equivariant
    (A K : Type) [CommRing A] [Field K] [Algebra A K] (q : ℕ)
    (R0 : Type) [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)]
    [IsScalarTower R0 K (maxUnram A K)] (S : Type) [Nonempty S] (D : BdryData A K q R0 S)
    (Λ : Type) [CommRing Λ] (M : Type) [AddCommGroup M] [Module Λ M]
    (ρ : Representation Λ (Pi1 A K) M)
    (ψ : Pi1 A K) (τ : S → S) (h : S → pi1geo A K q)
    (hτ : BdryCompat (pi1geo A K q) D.inertia ψ τ h) :
    (Function.Injective (h0ToBdry ρ (pi1geo A K q) D.inertia) ∧
      Function.Exact (h0ToBdry ρ (pi1geo A K q) D.inertia) (bdryToH1c ρ (pi1geo A K q) D.inertia) ∧
      Function.Exact (bdryToH1c ρ (pi1geo A K q) D.inertia) (h1cToH1 ρ (pi1geo A K q) D.inertia) ∧
      LinearMap.range (h1cToH1 ρ (pi1geo A K q) D.inertia) = H1par ρ (pi1geo A K q) D.inertia) ∧
    (∀ m : H0 ρ (pi1geo A K q),
      frobBdry ρ (pi1geo A K q) D.inertia ψ τ h hτ (h0ToBdry ρ (pi1geo A K q) D.inertia m) =
        h0ToBdry ρ (pi1geo A K q) D.inertia (frobH0 ρ (pi1geo A K q) ψ m)) ∧
    (∀ b : bdryInv ρ (pi1geo A K q) D.inertia,
      frobH1c ρ (pi1geo A K q) D.inertia ψ τ h hτ (bdryToH1c ρ (pi1geo A K q) D.inertia b) =
        bdryToH1c ρ (pi1geo A K q) D.inertia (frobBdry ρ (pi1geo A K q) D.inertia ψ τ h hτ b)) ∧
    (∀ x : H1c ρ (pi1geo A K q) D.inertia,
      h1cToH1 ρ (pi1geo A K q) D.inertia (frobH1c ρ (pi1geo A K q) D.inertia ψ τ h hτ x) =
        frobH1 ρ (pi1geo A K q) ψ (h1cToH1 ρ (pi1geo A K q) D.inertia x)) := by
  sorry
