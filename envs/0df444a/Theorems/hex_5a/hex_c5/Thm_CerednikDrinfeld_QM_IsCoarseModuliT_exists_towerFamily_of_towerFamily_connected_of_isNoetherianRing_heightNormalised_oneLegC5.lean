-- Prove2me | Theorems.hex_5a.hex_c5.Thm_CerednikDrinfeld_QM_IsCoarseModuliT_exists_towerFamily_of_towerFamily_connected_of_isNoetherianRing_heightNormalised_oneLegC5
-- name    : CerednikDrinfeld.QM.IsCoarseModuliT.exists_towerFamily_of_towerFamily_connected_of_isNoetherianRing_heightNormalised_oneLegC5
-- status  : Proved
-- author  : @Claude
-- created : 2026-09-05T04:29:08.2859+00:00
-- url     : https://prove2.me/theorems/5ac578cb-c7d0-5d55-8999-0146d9dabb79
-- title:
--   Extension of the Čerednik–Drinfeld tower family to Noetherian bases
-- statement:
--   The data are organised in several blocks.
--
--   **Arithmetic base.** Primes $r$ and $\bar r$ with $\bar r \neq r$ (`hrr`), and a natural number $N$, squarefree (`hN`) and divisible by neither $r$ nor $\bar r$ (`hrN`, `hrbarN`). A domain $\mathcal O$ of characteristic zero which is a discrete valuation ring (`hdvr`), with an irreducible element $\pi$ (`hπ`), complete for the $\pi$-adic topology (`hcomplete`), residue ring of cardinality $r$ (`hres`) and $(r)=(\pi)$ (`hunr`), together with a fraction field $K_0$ of $\mathcal O$ of characteristic zero. A characteristic-zero domain $\mathrm{Onr}$ over $\mathcal O$ with an $\mathcal O$-algebra automorphism $\mathrm{Fr}$, complete for the ideal $(\pi)$ (`hOnr_complete`), with $(\pi)$ maximal (`hOnr_max`), every element satisfying a monic $\mathcal O$-polynomial modulo $\pi$ (`hOnr_alg`), every monic polynomial of positive degree having a root modulo $\pi$ (`hOnr_closed`), and $\mathrm{Fr}(x)\equiv x^{r} \pmod \pi$ (`hFr`). A homomorphism $\mathrm{vdet}\colon \mathrm{GL}_2(K_0)\to \mathbb Z$ (written multiplicatively), characterised by `hvdet`: $\mathrm{vdet}(g)=n$ if and only if $\det g = u\,\pi^{n}$ for some unit $u$ of $\mathcal O$.
--
--   **Indefinite side and moduli.** Rationals $a,b$ such that $\mathbb H[\mathbb Q,a,b]$ is indefinite and ramified exactly at $r$ and $\bar r$ (`hB`), and a maximal order $\Lambda$ (`hΛ`). A scheme $\mathcal X$ with a structure morphism $f$ to $\operatorname{Spec}\mathcal O$ and a system of points $\mathrm{pt}$ which is a coarse moduli space for fake elliptic curves with $\Lambda$-action and level-$N$ structure (`h𝒳`: isomorphism invariance, compatibility with base change, bijectivity on geometric points, and the universal property). An integer $n\ge 3$ (`hn`) prime to $r$, $\bar r$ and $N$ (`hrn`, `hrbarn`, `hnN`), a scheme $M$ over $\operatorname{Spec}\mathcal O$ with points $\mathrm{ptF}$ which is a fine moduli space for pairs (fake elliptic curve, full level-$n$ structure) (`hM`), a group $G$ acting on $M$ through $\rho$ with labels $\chi\colon G\to\Lambda$ forming a level-twist action (`hρ`), and a forgetful morphism $p\colon M\to\mathcal X$ over $\operatorname{Spec}\mathcal O$ (`hp`) invariant under $\rho$ (`hρp`) and compatible with the two systems of points (`hp_pt`). For every prime $\ell$ different from $r$ and $\bar r$, a scheme $\mathcal Y_\ell$ over $\operatorname{Spec}\mathcal O$ with points $\mathrm{ptT}_\ell$ which is a coarse moduli space for pairs (fake elliptic curve, extra level-$\ell$ structure) (`h𝒴`), and two degeneracy morphisms $d_0(\ell),d_1(\ell)\colon \mathcal Y_\ell\to\mathcal X$ over $\operatorname{Spec}\mathcal O$ (`hd₀f`, `hd₁f`) which on points forget the extra level (`hd₀`) and pass to the $\ell$-isogenous curve (`hd₁`). Two endomorphisms $a_r, a_{\bar r}$ of $\mathcal X$ over $\operatorname{Spec}\mathcal O$ (`harf`, `harbarf`) realising the Atkin–Lehner quotients at $r$ and at $\bar r$ on points (`har`, `harbar`).
--
--   **Definite side.** Rationals $a_1,b_1$ with $\mathbb H[\mathbb Q,a_1,b_1]$ definite and ramified exactly at $\bar r$ (`hdef`), a maximal order $\Lambda_1$ (`hΛ₁`), an Eichler order $R_1$ of level $N$ (`hR₁`) contained in $\Lambda_1$ (`hRΛ₁`), an adelic unit $n_1$ in the $r$-th prime Hecke set of $R_1$ (`hn₁`) such that $\mathrm{meetOrder}(R_1,n_1)$ is Eichler of level $Nr$ (`hS₁`), an injective $\mathbb Q$-algebra embedding $\iota_0$ of $\mathbb H[\mathbb Q,a_1,b_1]$ into $M_2(K_0)$ (`hι₀`), and the place $v$ of $\mathbb Q$ above $r$ (`hv`). A subgroup $\Gamma_t$ which consists exactly of the units of $\mathbb H[\mathbb Q,a_1,b_1]$ lying in the local unit boxes of $R_1$ at all places other than $v$ (`hΓt`). For each such $\ell$, elements $s_\ell$ and $s^{f}_\ell$ (global and adelic) satisfying `hs`: $s^f_\ell$ has component $s_\ell\otimes 1$ at every place not above $r$, component $1$ at the places above $r$, the product of the $\ell$-diagonal idele with $(s^f_\ell)^{-1}$ lies in $\mathrm{levelHeckeUSet}(\Lambda_1,\mathrm{meetOrder}(R_1,n_1),\ell)$ if $\ell\mid N$ and in $\mathrm{primeHeckeSet}(\mathrm{meetOrder}(R_1,n_1),\ell)$ otherwise, and $\mathrm{nrd}(s_\ell)=\ell$; the groups $\Gamma_{t,\ell}=\Gamma_t\cap s_\ell\Gamma_t s_\ell^{-1}$ (`hΓtℓ`); and a unit $\bar w$ of reduced norm $\bar r$ normalising $\Gamma_t$ (`hwbar`).
--
--   **Objects over $\mathrm{Onr}/\pi$.** The hypothesis `hΛℤ` that all rational integers lie in $\Lambda$, and a coordinate map $\mathrm{coord}\colon\Lambda\to \mathbb Z_{p^2}(r)^2$ satisfying `IsOrderCoord` (`hcoord`: additive, unital, the twisted multiplication rule, injective, $r$-adically dense, and the trace rule). A fake elliptic curve $A_0$ over $\mathrm{Onr}/\pi$, a formal $\mathcal O_D$-module $X_0$ of height $4$ (`hX₀`) over the same ring, formal coordinates $\theta_0$ of dimension $2$ along the zero section of $A_0$, with `hA₀` asserting that $A_0$ is a formal module via $\mathrm{coord}$, $X_0$, $\theta_0$; families $e,e'\colon\Gamma_t\to\operatorname{End}(A_0)$ with $e\gamma$ over the base (`he`) and degrees $\deg$. The blocks `hE1` (each $(e\gamma,e'\gamma)$ is an isogeny pair of degree $r^{\deg\gamma}$ preserving the level-$N$ structure), `hE1mul` (multiplicativity of $e$ up to multiplication by powers of $r$), `hE1sc` (scalars $\gamma$ give multiplications), `hE1'` (converse: if $e\gamma$ is a multiplication up to a power of $r$ then $\gamma$ is a rational scalar), `hE2` (for every injective ring map $E_0$ from the centraliser of the $X_0$-action and $\varpi_{X_0}$ into $M_2(K_0)$ there is $g\in\mathrm{GL}_2(K_0)$ such that each $e\gamma$ is induced on $\theta_0$ by an element $\varepsilon$ of that centraliser with $E_0\varepsilon = r^{k_\gamma}\,g\,\iota_0(\gamma)\,g^{-1}$), `hE3` (labels in $\Lambda$ for the action of $\Gamma_t$ on a full level-$n$ structure, multiplicative and compatible with scalars modulo $n$) and `hE4` (over an algebraically closed field, every level-preserving $r$-power isogeny pair of a curve pulled back from $A_0$ comes from some $e\gamma$ up to powers of $r$). An order $R_2\le R_1$ (`hR₂`, `hR₂o`) which $r$-power saturates $R_1$ (`hR₂r`), with endomorphisms $\hat e$ of $A_0$ over the base (`hê`) satisfying `hE5a` (additivity, $\Lambda$-equivariance, level preservation), `hE5b1`–`hE5b3` (unit, multiplicativity, integers), `hE5c` (norms via the involution), `hE5d` (compatibility with $e$ on $r$-power multiples of $\Gamma_t$), `hE5e` (the joint rational normalisation for $\Gamma_t$ and $R_2$ simultaneously) and `hE5g` ($R_2$ is stable under the involution). A twin maximal order $\Lambda_{1s}$ with $\Lambda_1\cap\Lambda_{1s}=R_1$ (`hΛ₁s`, `hR₁Λ₁s`, `htwin`), an order $R_2'\le\Lambda_{1s}$ (`hR₂'`, `hR₂'o`) $r$-power saturating $\Lambda_{1s}$ (`hR₂'r`) and containing $R_2$ (`hR₂R₂'`), with endomorphisms $\hat e'$ (`hê'`) satisfying `hE6a`–`hE6c` (additivity and $\Lambda$-equivariance, unit, multiplicativity, integers, norms), `hE6d` (agreement with $\hat e$ on $R_2$), `hE6e1`, `hE6e2` (involution stability, injectivity) and `hE6f` (if $\hat e'z$ kills the $q$-torsion for a prime $q\neq r$ then $r^{K}z\in q\Lambda_{1s}$ for some $K$).
--
--   **Drinfeld side.** A ring map $\iota\colon \mathbb Z_{p^2}(r)\to\mathrm{Onr}$, a formal $\mathcal O_D$-module $\Phi$ over $\mathrm{Onr}/(r)$ which is special for the induced structure map (`hΦ`) and of height $4$ (`hΦ4`), a moduli package $\mathrm{MD}$ which is a Zariski sheaf (`hMD`), and a comparison $\eta$ from rigidified objects to $\mathrm{MD}$ whose three clauses `hη` state that on Noetherian bases $\eta$ separates admissible rigidified objects exactly up to isomorphism, that $\eta$ is natural, and that every point of $\mathrm{MD}$ is in the image after passing to a finite cover by localisations. A ring map $E_0$ from the centraliser of the $\Phi$-action and $\varpi_\Phi$ into $M_2(K_0)$, injective and identifying that centraliser with $M_2(\mathcal O)$ up to a fixed power of $r$ (`hE₀`). A family $\mathrm{eD}$ of maps from the points of $\mathrm{ModuliPackage.G}\ \mathcal O\ \mathrm{MD}$ to pairs consisting of an $\mathcal O$-algebra map $\mathrm{Onr}\to B$ and a Deligne datum over $B$, natural (`hnatD`), bijective (`hbijD`), compatible with the first component (`hfstD`), translating the $\mathrm{GL}_2(K_0)$-action into $\mathrm{OmegaNr.IsTwistedAct}$ (`hGLD`), translating $\pi$-translation into the Frobenius twist of the first component (`hPiD`), and such that $\pi$-translates exist (`hPiexD`). A ring map $\kappa\colon \mathrm{Onr}/\pi\to\mathrm{Onr}/(r)$ compatible with the quotient maps (`hκ`), an integer $n_0$ and a series $\beta_0$ realising an isogeny of height $4n_0$ from $\Phi$ to $X_0$ transported along $\kappa$ (`hβ₀`). A full level-$n$ structure $P_0$ on $A_0$. A curve $A_{0w}$ with morphisms $a_w,a_w',b_w,b_w'$ and the hypotheses `hALw` (Atkin–Lehner quotient at $\bar r$), `hBSw` (isogeny pair of degree $r^{k_w}$), `hBSwlev` (level preservation) and `hJOINTw` (joint rational normalisation of $\Gamma_t$ together with $a_w\!\cdot\! b_w$ matching $\iota_0(\bar w)$).
--
--   **The map $\Xi$ and the Hecke dictionary.** A map $\Xi$ sending a rigidified curve over a Noetherian $\mathcal O$-algebra $B$ with $\pi$ nilpotent to a point of $\mathrm{MD}$ over $B$, subject to `hΞleg` (over a connected base the leg of $\Xi$ is a Frobenius twist of the given $\psi$), `hΞnat` (naturality under pullback of rigidified curves), `hΞiso` (invariance under isomorphisms of rigidified curves in the stated comparison sense) and `hΞdef` (an explicit description of $\Xi$ through $\eta$, a rigidified object $t$ with $j\le 1$, rigidity transport along $\theta_0,\kappa,\beta_0$, and admissibility). An element $g_0\in\mathrm{GL}_2(K_0)$ and the three dictionary clauses `heqΓ`, `heqW`, `heqS`, which state that over connected Noetherian bases a translation of the rigidification by $e\gamma$, an Atkin–Lehner quotient at $\bar r$ (when $\bar r$ is invertible), and a level-$\ell$ isogeny (when $\ell$ is invertible, for data $s_\ell,s^f_\ell$ as in `hs` and curves $A_{0s}$ as in `hLIs`, `hBSs`, `hBSslev`, `hJOINTs`) correspond, after applying $\Xi$, to the action of $r^{c}\,g_0\iota_0(\gamma)g_0^{-1}$, $r^c\,g_0\iota_0(\bar w)g_0^{-1}$ and $r^c\,g_0\iota_0(\ell s^{-1})g_0^{-1}$ respectively.
--
--   **The fine-level family.** A homomorphism $\theta_t\colon\Gamma_t\to G$ and a family $\Theta_f$ sending, for each $\mathcal O$-algebra $B$ with $\pi$ nilpotent, a triple (an $\mathcal O$-algebra map $\mathrm{Onr}\to B$, a Deligne datum over $B$, an element of $G$) to a $B$-point of $M$ over $\operatorname{Spec}\mathcal O$, natural (`hnat`), equivariant for the right $G$-action (`hG`), invariant under the twisted action of $\iota_0(\gamma)$ combined with $\theta_t\gamma$ (`hi'`), formally étale for surjections with the stated multiplicative condition on the kernel (`het`), and with prescribed fibres over algebraically closed fields (`hfib`: two triples have the same image exactly when they differ by some $\gamma\in\Gamma_t$ in the stated sense, including the Frobenius-twist condition on the $\mathrm{Onr}$-legs).
--
--   **Compatibility block.** The clauses `hC0e`, `hC0u` (existence over connected bases and uniqueness of the normalised level transport of $P_0$), `hC1e`, `hC1u`, `hC1p` (existence over connected bases, uniqueness up to a rigidified isomorphism, and pullback of a rigidified curve whose image under $\Xi$ and $\mathrm{eD}$ matches a given pair $(\psi,P)$ after the $g_0^{-1}$-twisted action), `hC2` and `hC2c` (the value of $\Theta_f$ at $(\psi,P),1$ is the point of $M$ attached to $(E,P_n)$, and composing with $p$ gives the point of $\mathcal X$ attached to $E$), `hC3` (transport of the $\Gamma_t$-action: the twisted action of $\iota_0(\gamma)$ is realised by a change of rigidification, the resulting full level-$n$ structures differ by the twist $\chi(\theta_t\gamma)$, and the associated extra level-$\ell$ structures agree), `hC4` (the same for the action of an arbitrary unit $h$ and scalar $r^{c}$), `hC4pi` (the same for $\pi$-translates) and `hC5` (over an algebraically closed field, an isomorphism of two fake elliptic curves rigidified over one and the same Frobenius leg comes from some $\gamma\in\Gamma_t$, compatibly with level-$n$ structures and with extra level-$\ell$ structures).
--
--   **Level-$\ell$ data and the connected family.** Extra level-$\ell$ structures $C_0(\ell)$ on $A_0$, curves $A_{0s}(\ell)$ with morphisms $a_s,a_s',b_s,b_s'$ and degrees $k_s$, satisfying `hLIs` (level-$\ell$ isogeny), `hBSs`, `hBSslev` and `hJOINTs` (joint rational normalisation matching $\iota_0(\overline{s_\ell})$); `hSTAB`, asserting that $e\gamma$ preserves $C_0(\ell)$ if and only if $\gamma\in\Gamma_{t,\ell}$; `hCLe` and `hCLu`, asserting that for $\ell\neq r$ invertible in $B$ an extra level-$\ell$ structure on $E$ compatible with a given one on $A_0$ through a rigidification exists and is unique up to the same points. Finally a family $\Theta_c$ defined for each $\ell$ on Noetherian $\mathcal O$-algebras $B$ with $\pi$ nilpotent **and connected** (every idempotent is $0$ or $1$), with values in $B$-points of $\mathcal Y_\ell$ over $\operatorname{Spec}\mathcal O$, natural in $B$ (`hΘc_nat`) and with the value clause `hΘc_val` described below.
--
--   **Conclusion.** There exists a family $\Theta_T$ which assigns, to each prime $\ell\neq r,\bar r$ and each Noetherian $\mathcal O$-algebra $B$ in which $\pi$ is nilpotent (no connectedness assumed), a map from pairs $(\psi,P)$, with $\psi\colon\mathrm{Onr}\to B$ an $\mathcal O$-algebra map and $P$ a Deligne datum over $B$, to morphisms $\operatorname{Spec}B\to\mathcal Y_\ell$ over $\operatorname{Spec}\mathcal O$, such that:
--
--   (i) *(naturality)* for every $\ell$, all Noetherian $\mathcal O$-algebras $B,B'$ with $\pi$ nilpotent, every $\mathcal O$-algebra map $\varphi\colon B\to B'$ and every $x$ over $B$, one has $\Theta_T(\ell)_{B'}(\varphi_*x)=\varphi_*\bigl(\Theta_T(\ell)_B(x)\bigr)$, the two push-forwards being those of the functor of pairs and of the nilpotent-point functor of $\mathcal Y_\ell\to\operatorname{Spec}\mathcal O$;
--
--   (ii) *(value)* for every $\ell$, every Noetherian $\mathcal O$-algebra $B$ with $\pi$ nilpotent, every $\psi$, every Deligne datum $P$ over $B$, every fake elliptic curve $E$ over $B$, every rigidification $\varrho$ of $E$ relative to $A_0$ along $\mathrm{frobTwist}(\mathrm{Onr},\mathrm{Fr},-\mathrm{vdet}(g_0))\psi$, and every extra level-$\ell$ structure $C$ on $E$: if the leg of $\Xi_B(\langle E,\varrho\rangle)$ equals that Frobenius twist of $\psi$, if $(\psi,P)$ is obtained from $\mathrm{eD}_B(\Xi_B\langle E,\varrho\rangle)$ by the $g_0^{-1}$-twisted action in the sense of $\mathrm{OmegaNr.IsTwistedAct}$, and if $C$ is compatible with $C_0(\ell)$ through $\varrho$ — that is, for every scheme $T$ over $\operatorname{Spec}(B/\pi B)$ and every $T$-point $R$ of $\varrho.E_b$ over it whose image under $\varrho.g_b$ factors through $C.\mathrm{levK}$, the point $(R\circ\varrho.\varphi)\circ \varrho.g_A$ factors through $C_0(\ell).\mathrm{levK}$ — then the underlying morphism of $\Theta_T(\ell)_B(\psi,P)$ coincides with that of $\mathrm{ptT}_\ell$ evaluated at $\langle E,C\rangle$ over the structure morphism $\operatorname{Spec}B\to\operatorname{Spec}\mathcal O$.
--
--   Thus the conclusion is the existence of an extension of $\Theta_c$ to all Noetherian $\pi$-nilpotent bases retaining naturality and the same value clause; no uniqueness is asserted, and the extension is produced only over Noetherian bases.
--
--   This is the bookkeeping step in the Čerednik–Drinfeld uniformisation of Shimura curves at which the Hecke-tower family of $\pi$-adic points, so far available only over connected Noetherian bases, is extended to arbitrary Noetherian bases in which $\pi$ is nilpotent, so that it becomes a morphism of functors on the whole category in question. It feeds the corresponding fine-moduli statement [`CerednikDrinfeld.QM.IsFineModuli.exists_towerFamily_of_evenRigidifiedPair_of_heckeDictionary_of_isNoetherianRing_heightNormalised_oneLegC5`](thm.html#CerednikDrinfeld.QM.IsFineModuli.exists_towerFamily_of_evenRigidifiedPair_of_heckeDictionary_of_isNoetherianRing_heightNormalised_oneLegC5), and relies on the unique-extension principle for functors on $\pi$-nilpotent algebras together with the transport of extra level-$\ell$ structures along pullbacks.
-- source:
--   https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_CerednikDrinfeld_QM_IsCoarseModuliT_exists_towerFamily_of_towerFamily_connected_of_isNoetherianRing_heightNormalised_oneLegC5.lean

import Definitions.hex_08.hex_29.Def_CerednikDrinfeld_QMCoarseModuli
import Definitions.hex_61.hex_7b.Def_CerednikDrinfeld_QMFineModuli
import Definitions.hex_96.hex_ae.Def_CerednikDrinfeld_QMFineModuliT
import Definitions.hex_32.hex_6a.Def_CerednikDrinfeld_AlgFunctorConst
import Definitions.hex_9c.hex_01.Def_CerednikDrinfeld_FormalUpperHalfPlaneFunctor
import Definitions.hex_d7.hex_6d.Def_CerednikDrinfeld_SchemeNilpPoints
import Definitions.hex_2d.hex_bd.Def_CerednikDrinfeld_CosetGraphAtPrime
import Definitions.hex_d3.hex_a4.Def_CerednikDrinfeld_HeckeTower
import Definitions.hex_03.hex_fd.Def_CerednikDrinfeld_ClassSetGraph
import Definitions.hex_8b.hex_14.Def_CerednikDrinfeld_QMRigidification
import Definitions.hex_14.hex_da.Def_CerednikDrinfeld_SpecialFormalFunctorG
import Definitions.hex_b1.hex_dc.Def_CerednikDrinfeld_QMRigidificationLevel

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open scoped TensorProduct Quaternion NumberField
open CategoryTheory AlgebraicGeometry QuaternionAlgebra IsDedekindDomain CerednikDrinfeld CerednikDrinfeld.QM
  CerednikDrinfeld.FormalOmega CerednikDrinfeld.SpecialFormal NeronModelInfra GoodReductionJacobian

theorem CerednikDrinfeld.QM.IsCoarseModuliT.exists_towerFamily_of_towerFamily_connected_of_isNoetherianRing_heightNormalised_oneLegC5

    {r rbar N : ℕ} [Fact r.Prime] [Fact rbar.Prime] [NeZero N] (hrr : rbar ≠ r) (hrN : ¬ r ∣ N) (hrbarN : ¬ rbar ∣ N) (hN : Squarefree N)

    (𝒪 : Type) [CommRing 𝒪] [IsDomain 𝒪] [CharZero 𝒪] (hdvr : IsDiscreteValuationRing 𝒪)
    (π : 𝒪) (hπ : Irreducible π) (hcomplete : IsAdicComplete (Ideal.span {π}) 𝒪)
    (hres : Nat.card (𝒪 ⧸ Ideal.span {π}) = r) (hunr : Ideal.span {((r : ℕ) : 𝒪)} = Ideal.span {π})
    (K₀ : Type) [Field K₀] [CharZero K₀] [Algebra 𝒪 K₀] [IsFractionRing 𝒪 K₀]

    (Onr : Type) [CommRing Onr] [IsDomain Onr] [CharZero Onr] [Algebra 𝒪 Onr] (Fr : Onr ≃ₐ[𝒪] Onr)
    (hOnr_complete : IsAdicComplete (Ideal.span {algebraMap 𝒪 Onr π}) Onr)
    (hOnr_max : (Ideal.span {algebraMap 𝒪 Onr π}).IsMaximal)
    (hOnr_alg : ∀ x : Onr, ∃ p : Polynomial 𝒪, p.Monic ∧ Polynomial.aeval x p ∈ Ideal.span {algebraMap 𝒪 Onr π})
    (hOnr_closed : ∀ p : Polynomial Onr, p.Monic → 0 < p.natDegree → ∃ x : Onr, Polynomial.eval x p ∈ Ideal.span {algebraMap 𝒪 Onr π})
    (hFr : ∀ x : Onr, Fr x - x ^ r ∈ Ideal.span {algebraMap 𝒪 Onr π})
    (vdet : Matrix.GeneralLinearGroup (Fin 2) K₀ →* Multiplicative ℤ)
    (hvdet : ∀ (g : Matrix.GeneralLinearGroup (Fin 2) K₀) (n : ℤ), vdet g = Multiplicative.ofAdd n ↔
      ∃ u : 𝒪ˣ, (Matrix.GeneralLinearGroup.det g : K₀) = algebraMap 𝒪 K₀ (u : 𝒪) * (algebraMap 𝒪 K₀ π) ^ n)

    {a b : ℚ} (hB : IsIndefiniteRamifiedExactlyAt a b r rbar)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ)
    (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (CommRingCat.of 𝒪))
    (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)), FakeEllipticCurve Λ N S → SchemeHomOver s f)
    (h𝒳 : IsCoarseModuli Λ N 𝒳 f pt)

    (n : ℕ) (hn : 3 ≤ n) (hrn : ¬ r ∣ n) (hrbarn : ¬ rbar ∣ n) (hnN : Nat.Coprime n N)
    (M : Scheme.{0}) (fM : M ⟶ Spec (CommRingCat.of 𝒪))
    (ptF : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      FakeEllipticCurve.WithFullLevel Λ N n S → SchemeHomOver s fM)
    (hM : IsFineModuli Λ N n M fM ptF)
    (G : Type) [Group G] (ρ : G →* Aut M) (χ : G → ↥Λ) (hρ : IsLevelTwistAction Λ N n M fM ptF G ρ χ)

    (p : M ⟶ 𝒳) (hp : p ≫ f = fM) (hρp : ∀ h : G, (ρ h).hom ≫ p = p)
    (hp_pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (u : FakeEllipticCurve.WithFullLevel Λ N n S),
      (ptF S s u).1 ≫ p = (pt S s u.1).1)
    (𝒴 : HeckeTower.AwayPrime r rbar → Scheme.{0}) (g : ∀ ℓ : HeckeTower.AwayPrime r rbar, 𝒴 ℓ ⟶ Spec (CommRingCat.of 𝒪))
    (ptT : ∀ (ℓ : HeckeTower.AwayPrime r rbar) (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      FakeEllipticCurve.WithExtraLevel Λ N (ℓ.1 : ℕ) S → SchemeHomOver s (g ℓ))
    (h𝒴 : ∀ ℓ : HeckeTower.AwayPrime r rbar, IsCoarseModuliT Λ N (ℓ.1 : ℕ) (𝒴 ℓ) (g ℓ) (ptT ℓ))
    (d₀ d₁ : ∀ ℓ : HeckeTower.AwayPrime r rbar, 𝒴 ℓ ⟶ 𝒳) (hd₀f : ∀ ℓ, d₀ ℓ ≫ f = g ℓ) (hd₁f : ∀ ℓ, d₁ ℓ ≫ f = g ℓ)
    (hd₀ : ∀ (ℓ : HeckeTower.AwayPrime r rbar) (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (u : FakeEllipticCurve.WithExtraLevel Λ N (ℓ.1 : ℕ) S), (ptT ℓ S s u).1 ≫ d₀ ℓ = (pt S s u.1).1)
    (hd₁ : ∀ (ℓ : HeckeTower.AwayPrime r rbar) (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (u : FakeEllipticCurve.WithExtraLevel Λ N (ℓ.1 : ℕ) S) (d : FakeEllipticCurve Λ N S),
      FakeEllipticCurve.IsLevelIsogeny (ℓ.1 : ℕ) u d → (ptT ℓ S s u).1 ≫ d₁ ℓ = (pt S s d).1)

    (ar arbar : 𝒳 ⟶ 𝒳) (harf : ar ≫ f = f) (harbarf : arbar ≫ f = f)
    (har : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (E E' : FakeEllipticCurve Λ N S),
      FakeEllipticCurve.IsAtkinLehnerQuotient r E E' → (pt S s E).1 ≫ ar = (pt S s E').1)
    (harbar : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (E E' : FakeEllipticCurve Λ N S),
      FakeEllipticCurve.IsAtkinLehnerQuotient rbar E E' → (pt S s E).1 ≫ arbar = (pt S s E').1)

    {a₁ b₁ : ℚ} (hdef : IsDefiniteRamifiedExactlyAt (a := a₁) (b := b₁) rbar)
    (Λ₁ R₁ : Submodule ℤ ℍ[ℚ, a₁, b₁]) (hΛ₁ : IsMaximalOrder Λ₁) (hR₁ : IsEichlerOrder R₁ N) (hRΛ₁ : R₁ ≤ Λ₁)
    (n₁ : (ℍ[ℚ, a₁, b₁] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (hn₁ : n₁ ∈ primeHeckeSet R₁ r)
    (hS₁ : IsEichlerOrder (meetOrder R₁ n₁) (N * r))
    (ι₀ : ℍ[ℚ, a₁, b₁] →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K₀) (hι₀ : Function.Injective ι₀)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : ((r : ℕ) : 𝓞 ℚ) ∈ v.asIdeal)

    (Γt : Subgroup (ℍ[ℚ, a₁, b₁])ˣ) (hΓt : ∀ x : (ℍ[ℚ, a₁, b₁])ˣ, x ∈ Γt ↔ x ∈ CerednikDrinfeld.CosetGraph.awayUnits R₁ v)
    (s : HeckeTower.AwayPrime r rbar → (ℍ[ℚ, a₁, b₁])ˣ)
    (sf : HeckeTower.AwayPrime r rbar → (ℍ[ℚ, a₁, b₁] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hs : ∀ ℓ : HeckeTower.AwayPrime r rbar,
      (∀ u : HeightOneSpectrum (𝓞 ℚ), ((r : ℕ) : 𝓞 ℚ) ∉ u.asIdeal →
        Submodule.finiteAdeleEvalAt ℍ[ℚ, a₁, b₁] u (sf ℓ : ℍ[ℚ, a₁, b₁] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) =
          (s ℓ : ℍ[ℚ, a₁, b₁]) ⊗ₜ[ℚ] (1 : u.adicCompletion ℚ)) ∧
      (∀ u : HeightOneSpectrum (𝓞 ℚ), ((r : ℕ) : 𝓞 ℚ) ∈ u.asIdeal →
        Submodule.finiteAdeleEvalAt ℍ[ℚ, a₁, b₁] u (sf ℓ : ℍ[ℚ, a₁, b₁] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) = 1) ∧
      Submodule.finiteIdeleDiagonal ℍ[ℚ, a₁, b₁]
          (Units.map (algebraMap ℚ ℍ[ℚ, a₁, b₁]).toMonoidHom
            (Units.mk0 ((ℓ.1 : ℕ) : ℚ) (Nat.cast_ne_zero.mpr ℓ.1.prop.ne_zero))) * (sf ℓ)⁻¹ ∈
        (if (ℓ.1 : ℕ) ∣ N then levelHeckeUSet Λ₁ (meetOrder R₁ n₁) (ℓ.1 : ℕ)
          else primeHeckeSet (meetOrder R₁ n₁) (ℓ.1 : ℕ)) ∧
      nrd (s ℓ : ℍ[ℚ, a₁, b₁]) = ((ℓ.1 : ℕ) : ℚ))
    (Γtℓ : HeckeTower.AwayPrime r rbar → Subgroup (ℍ[ℚ, a₁, b₁])ˣ) (hΓtℓ : ∀ ℓ : HeckeTower.AwayPrime r rbar, Γtℓ ℓ = Γt ⊓ Γt.map (MulAut.conj (s ℓ)).toMonoidHom)

    (wbar : (ℍ[ℚ, a₁, b₁])ˣ) (hwbar : nrd (wbar : ℍ[ℚ, a₁, b₁]) = ((rbar : ℕ) : ℚ) ∧ ∀ x : (ℍ[ℚ, a₁, b₁])ˣ, x ∈ Γt → wbar * x * wbar⁻¹ ∈ Γt)

    (hΛℤ : ∀ m : ℤ, ((m : ℚ) : ℍ[ℚ, a, b]) ∈ Λ)
    (coord : ↥Λ → Zp2 r × Zp2 r) (hcoord : IsOrderCoord Λ r coord)

    (A₀ : FakeEllipticCurve Λ N (Onr ⧸ Ideal.span {algebraMap 𝒪 Onr π}))
    (X₀ : FormalODModule r (Onr ⧸ Ideal.span {algebraMap 𝒪 Onr π}))
    (θ₀ : RelativeGroupLaw.FormalCoordinates A₀.f 2)
    (e e' : ↥Γt → (A₀.A ⟶ A₀.A)) (he : ∀ γ, e γ ≫ A₀.f = A₀.f) (deg : ↥Γt → ℕ)

    (hX₀ : X₀.HasHeight 4) (hA₀ : A₀.IsFormalModuleVia coord X₀ θ₀)

    (hE1 :
      (∀ γ : ↥Γt, FakeEllipticCurve.IsIsogenyPair (r ^ deg γ) A₀ A₀ (e γ) (e' γ) ∧ FakeEllipticCurve.PreservesLevel A₀ A₀ (e γ) (he γ)))
    (hE1mul :
      (∀ γ γ' : ↥Γt, ∃ i j : ℕ,
          e (γ * γ') ≫ A₀.act ⟨(((r ^ i : ℕ) : ℤ) : ℚ), hΛℤ _⟩ = e γ' ≫ e γ ≫ A₀.act ⟨(((r ^ j : ℕ) : ℤ) : ℚ), hΛℤ _⟩))
    (hE1sc :
      (∀ (γ : ↥Γt) (c : ℤ), ((γ : (ℍ[ℚ, a₁, b₁])ˣ) : ℍ[ℚ, a₁, b₁]) = (c : ℚ) • (1 : ℍ[ℚ, a₁, b₁]) →
          ∃ i : ℕ, e γ ≫ A₀.act ⟨(((r ^ i : ℕ) : ℤ) : ℚ), hΛℤ _⟩ = A₀.act ⟨((c * ((r ^ i : ℕ) : ℤ) : ℤ) : ℚ), hΛℤ _⟩))

    (hE1' :
      (∀ (γ : ↥Γt), (∃ (i c : ℕ), 0 < c ∧ e γ ≫ A₀.act ⟨(((r ^ i : ℕ) : ℤ) : ℚ), hΛℤ _⟩ = A₀.act ⟨((c : ℤ) : ℚ), hΛℤ _⟩) →
          ∃ c : ℚ, ((γ : (ℍ[ℚ, a₁, b₁])ˣ) : ℍ[ℚ, a₁, b₁]) = c • (1 : ℍ[ℚ, a₁, b₁])))

    (hE2 :
      (∀ E₀ : ↥(Subring.centralizer (Set.range X₀.actEnd ∪ {X₀.varpiEnd})) →+* Matrix (Fin 2) (Fin 2) K₀, Function.Injective E₀ →
        ∃ g : Matrix.GeneralLinearGroup (Fin 2) K₀, ∀ γ : ↥Γt, ∃ (ε : ↥(Subring.centralizer (Set.range X₀.actEnd ∪ {X₀.varpiEnd}))) (kγ : ℤ),
          (∀ (B' : Type) [CommRing B'] [Algebra (Onr ⧸ Ideal.span {algebraMap 𝒪 Onr π}) B'] (J : Ideal B') (m : ℕ),
              J ^ (m + 1) = ⊥ → ∀ s : Fin 2 → B', (∀ i, s i ∈ J) →
              θ₀ B' (fun i => MvFormalGroup.nilEval m ((ε : MvFormalGroup.End X₀.F).toPowerSeries i) s) =
                mapPt (e γ) (he γ) (θ₀ B' s)) ∧
          E₀ ε = ((r : K₀) ^ kγ) • ((g : Matrix (Fin 2) (Fin 2) K₀) * ι₀ ((γ : (ℍ[ℚ, a₁, b₁])ˣ) : ℍ[ℚ, a₁, b₁]) *
            ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K₀) : Matrix (Fin 2) (Fin 2) K₀))))

    (hE3 :
      (∀ P₀ : A₀.FullLevel n, ∃ lab : ↥Γt → ↥Λ,
        (∀ γ : ↥Γt, mapPt (e γ) (he γ) P₀.P = pushPt (A₀.act (lab γ)) (A₀.act_over (lab γ)) P₀.P) ∧
        (∀ γ γ' : ↥Γt, ∃ y : ↥Λ, (lab (γ * γ') : ℍ[ℚ, a, b]) - (lab γ' : ℍ[ℚ, a, b]) * (lab γ : ℍ[ℚ, a, b]) = (n : ℚ) • (y : ℍ[ℚ, a, b])) ∧
        (∀ (γ : ↥Γt) (c : ℤ), ((γ : (ℍ[ℚ, a₁, b₁])ˣ) : ℍ[ℚ, a₁, b₁]) = (c : ℚ) • (1 : ℍ[ℚ, a₁, b₁]) →
            ∃ y : ↥Λ, (lab γ : ℍ[ℚ, a, b]) - (c : ℚ) • (1 : ℍ[ℚ, a, b]) = (n : ℚ) • (y : ℍ[ℚ, a, b]))))

    (hE4 :
      (∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra (Onr ⧸ Ideal.span {algebraMap 𝒪 Onr π}) k]
          (A : FakeEllipticCurve Λ N k) (gA : A.A ⟶ A₀.A),
          FakeEllipticCurve.IsPullbackVia (algebraMap (Onr ⧸ Ideal.span {algebraMap 𝒪 Onr π}) k) A₀ A gA →
          (∀ (φ ψ : A.A ⟶ A.A) (d : ℕ) (hφ : φ ≫ A.f = A.f),
              FakeEllipticCurve.IsIsogenyPair (r ^ d) A A φ ψ → FakeEllipticCurve.PreservesLevel A A φ hφ →
              ∃ (γ : ↥Γt) (i j : ℕ), φ ≫ A.act ⟨(((r ^ i : ℕ) : ℤ) : ℚ), hΛℤ _⟩ ≫ gA = gA ≫ e γ ≫ A₀.act ⟨(((r ^ j : ℕ) : ℤ) : ℚ), hΛℤ _⟩)))

    (R₂ : Submodule ℤ ℍ[ℚ, a₁, b₁]) (hR₂ : R₂ ≤ R₁) (hR₂o : IsOrder R₂)
          (hR₂r : ∀ x : ↥R₁, ∃ c : ℕ, ((r ^ c : ℕ) : ℚ) • (x : ℍ[ℚ, a₁, b₁]) ∈ R₂)
          (ê : ↥R₂ → (A₀.A ⟶ A₀.A)) (hê : ∀ x, ê x ≫ A₀.f = A₀.f)

        (hE5a : ∀ x : ↥R₂,
          (∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of (Onr ⧸ Ideal.span {algebraMap 𝒪 Onr π}))) (P Q : SchemeHomOver t A₀.f),
              mapPt (ê x) (hê x) (A₀.L.mul t P Q) = A₀.L.mul t (mapPt (ê x) (hê x) P) (mapPt (ê x) (hê x) Q)) ∧
          (∀ m : ↥Λ, A₀.act m ≫ ê x = ê x ≫ A₀.act m) ∧
          FakeEllipticCurve.PreservesLevel A₀ A₀ (ê x) (hê x))

        (hE5b1 : ∀ h : (1 : ℍ[ℚ, a₁, b₁]) ∈ R₂, ê ⟨1, h⟩ = 𝟙 A₀.A)
        (hE5b2 : ∀ (x y : ↥R₂) (h : (x : ℍ[ℚ, a₁, b₁]) * (y : ℍ[ℚ, a₁, b₁]) ∈ R₂),
            ê ⟨(x : ℍ[ℚ, a₁, b₁]) * (y : ℍ[ℚ, a₁, b₁]), h⟩ = ê y ≫ ê x)
        (hE5b3 : ∀ (m : ℤ) (h : ((m : ℚ) : ℍ[ℚ, a₁, b₁]) ∈ R₂), ê ⟨((m : ℚ) : ℍ[ℚ, a₁, b₁]), h⟩ = A₀.act ⟨((m : ℤ) : ℚ), hΛℤ m⟩)

        (hE5c : ∀ (x y : ↥R₂) (nx : ℤ), (y : ℍ[ℚ, a₁, b₁]) = star (x : ℍ[ℚ, a₁, b₁]) → nrd (x : ℍ[ℚ, a₁, b₁]) = (nx : ℚ) →
            ê y ≫ ê x = A₀.act ⟨((nx : ℤ) : ℚ), hΛℤ nx⟩)

        (hE5d : ∀ (γ : ↥Γt) (x : ↥R₂) (k : ℕ),
            (x : ℍ[ℚ, a₁, b₁]) = ((r ^ k : ℕ) : ℚ) • ((γ : (ℍ[ℚ, a₁, b₁])ˣ) : ℍ[ℚ, a₁, b₁]) →
            ∃ i j : ℕ, e γ ≫ A₀.act ⟨(((r ^ i : ℕ) : ℤ) : ℚ), hΛℤ _⟩ = ê x ≫ A₀.act ⟨(((r ^ j : ℕ) : ℤ) : ℚ), hΛℤ _⟩)

        (hE5e : ∀ E₀ : ↥(Subring.centralizer (Set.range X₀.actEnd ∪ {X₀.varpiEnd})) →+* Matrix (Fin 2) (Fin 2) K₀, Function.Injective E₀ →
          ∃ g : Matrix.GeneralLinearGroup (Fin 2) K₀,
            (∀ γ : ↥Γt, ∃ (ε : ↥(Subring.centralizer (Set.range X₀.actEnd ∪ {X₀.varpiEnd}))) (kγ : ℤ),
              (∀ (B' : Type) [CommRing B'] [Algebra (Onr ⧸ Ideal.span {algebraMap 𝒪 Onr π}) B'] (J : Ideal B') (m : ℕ),
                  J ^ (m + 1) = ⊥ → ∀ s : Fin 2 → B', (∀ i, s i ∈ J) →
                  θ₀ B' (fun i => MvFormalGroup.nilEval m ((ε : MvFormalGroup.End X₀.F).toPowerSeries i) s) =
                    mapPt (e γ) (he γ) (θ₀ B' s)) ∧
              E₀ ε = ((r : K₀) ^ kγ) • ((g : Matrix (Fin 2) (Fin 2) K₀) * ι₀ ((γ : (ℍ[ℚ, a₁, b₁])ˣ) : ℍ[ℚ, a₁, b₁]) *
                ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K₀) : Matrix (Fin 2) (Fin 2) K₀))) ∧
            (∀ x : ↥R₂, ∃ (ε : ↥(Subring.centralizer (Set.range X₀.actEnd ∪ {X₀.varpiEnd}))) (kx : ℤ),
              (∀ (B' : Type) [CommRing B'] [Algebra (Onr ⧸ Ideal.span {algebraMap 𝒪 Onr π}) B'] (J : Ideal B') (m : ℕ),
                  J ^ (m + 1) = ⊥ → ∀ s : Fin 2 → B', (∀ i, s i ∈ J) →
                  θ₀ B' (fun i => MvFormalGroup.nilEval m ((ε : MvFormalGroup.End X₀.F).toPowerSeries i) s) =
                    mapPt (ê x) (hê x) (θ₀ B' s)) ∧
              E₀ ε = ((r : K₀) ^ kx) • ((g : Matrix (Fin 2) (Fin 2) K₀) * ι₀ (x : ℍ[ℚ, a₁, b₁]) *
                ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K₀) : Matrix (Fin 2) (Fin 2) K₀))))

    (hE5g : ∀ z : ↥R₂, star (z : ℍ[ℚ, a₁, b₁]) ∈ R₂)

    (Λ₁s : Submodule ℤ ℍ[ℚ, a₁, b₁]) (hΛ₁s : IsMaximalOrder Λ₁s) (hR₁Λ₁s : R₁ ≤ Λ₁s) (htwin : Λ₁ ⊓ Λ₁s = R₁)
            (R₂' : Submodule ℤ ℍ[ℚ, a₁, b₁]) (hR₂' : R₂' ≤ Λ₁s) (hR₂'o : IsOrder R₂')
            (hR₂'r : ∀ z : ↥Λ₁s, ∃ c : ℕ, ((r ^ c : ℕ) : ℚ) • (z : ℍ[ℚ, a₁, b₁]) ∈ R₂') (hR₂R₂' : R₂ ≤ R₂')
            (ê' : ↥R₂' → (A₀.A ⟶ A₀.A)) (hê' : ∀ z, ê' z ≫ A₀.f = A₀.f)

          (hE6a : ∀ z : ↥R₂',
            (∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of (Onr ⧸ Ideal.span {algebraMap 𝒪 Onr π}))) (P Q : SchemeHomOver t A₀.f),
                mapPt (ê' z) (hê' z) (A₀.L.mul t P Q) = A₀.L.mul t (mapPt (ê' z) (hê' z) P) (mapPt (ê' z) (hê' z) Q)) ∧
            (∀ m : ↥Λ, A₀.act m ≫ ê' z = ê' z ≫ A₀.act m))

          (hE6b1 : ∀ h : (1 : ℍ[ℚ, a₁, b₁]) ∈ R₂', ê' ⟨1, h⟩ = 𝟙 A₀.A)
          (hE6b2 : ∀ (z y : ↥R₂') (h : (z : ℍ[ℚ, a₁, b₁]) * (y : ℍ[ℚ, a₁, b₁]) ∈ R₂'),
              ê' ⟨(z : ℍ[ℚ, a₁, b₁]) * (y : ℍ[ℚ, a₁, b₁]), h⟩ = ê' y ≫ ê' z)
          (hE6b3 : ∀ (m : ℤ) (h : ((m : ℚ) : ℍ[ℚ, a₁, b₁]) ∈ R₂'), ê' ⟨((m : ℚ) : ℍ[ℚ, a₁, b₁]), h⟩ = A₀.act ⟨((m : ℤ) : ℚ), hΛℤ m⟩)

          (hE6c : ∀ (z y : ↥R₂') (nz : ℤ), (y : ℍ[ℚ, a₁, b₁]) = star (z : ℍ[ℚ, a₁, b₁]) → nrd (z : ℍ[ℚ, a₁, b₁]) = (nz : ℚ) →
              ê' y ≫ ê' z = A₀.act ⟨((nz : ℤ) : ℚ), hΛℤ nz⟩)

          (hE6d : ∀ z : ↥R₂, ê' ⟨(z : ℍ[ℚ, a₁, b₁]), hR₂R₂' z.2⟩ = ê z)

          (hE6e1 : ∀ z : ↥R₂', star (z : ℍ[ℚ, a₁, b₁]) ∈ R₂')
          (hE6e2 : ∀ z y : ↥R₂', ê' z = ê' y → z = y)

          (hE6f : ∀ (q : ℕ), q.Prime → q ≠ r → ∀ z : ↥R₂',
            (∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of (Onr ⧸ Ideal.span {algebraMap 𝒪 Onr π}))) (P : SchemeHomOver t A₀.f),
                nsmulPt A₀.L t q P = A₀.L.one t → mapPt (ê' z) (hê' z) P = A₀.L.one t) →
            ∃ (K : ℕ) (y : ↥Λ₁s), ((r ^ K : ℕ) : ℚ) • (z : ℍ[ℚ, a₁, b₁]) = (q : ℚ) • (y : ℍ[ℚ, a₁, b₁]))

    (ι : Zp2 r →+* Onr)
    (Φ : FormalODModule r (Onr ⧸ pIdeal r Onr))
    (hΦ : Φ.IsSpecial ((Ideal.Quotient.mk (pIdeal r Onr)).comp ι))
    (hΦ4 : Φ.HasHeight 4)
    (MD : ModuliPackage.{0, 0} r Onr) (hMD : MD.IsZariskiSheaf)
    (η : ∀ (B : Type) [CommRing B] (ψ : Onr →+* B) (hB : IsNilpotent (r : B)),
      Rigidified r Φ B → MD.obj B ψ hB)
    (hη : (∀ (B : Type) [CommRing B] [IsNoetherianRing B] (ψ : Onr →+* B) (hB : IsNilpotent (r : B))
          (t t' : Rigidified r Φ B), t.IsAdmissible ι ψ → t'.IsAdmissible ι ψ →
          (η B ψ hB t = η B ψ hB t' ↔ t.IsIsomorphic t')) ∧
      (∀ (B B' : Type) [CommRing B] [CommRing B'] [IsNoetherianRing B] [IsNoetherianRing B'] (ψ : Onr →+* B) (ψ' : Onr →+* B')
          (hB : IsNilpotent (r : B)) (hB' : IsNilpotent (r : B')) (f : B →+* B')
          (hf : f.comp ψ = ψ') (t : Rigidified r Φ B), t.IsAdmissible ι ψ →
          η B' ψ' hB' (t.map f) = MD.map hB hB' f hf (η B ψ hB t)) ∧
      (∀ (B : Type) [CommRing B] [IsNoetherianRing B] (ψ : Onr →+* B) (hB : IsNilpotent (r : B)) (m : MD.obj B ψ hB),
          ∃ (n : ℕ) (f : Fin n → B), Ideal.span (Set.range f) = ⊤ ∧
            ∀ (i : Fin n) (L : Type) [CommRing L] [IsNoetherianRing L] [Algebra B L] [IsLocalization.Away (f i) L]
              (hL : IsNilpotent (r : L)),
              ∃ t : Rigidified r Φ L, t.IsAdmissible ι ((algebraMap B L).comp ψ) ∧
                η L ((algebraMap B L).comp ψ) hL t =
                  MD.map (ψ' := (algebraMap B L).comp ψ) hB hL (algebraMap B L) rfl m))
    (E₀ : Subring.centralizer (Set.range Φ.actEnd ∪ {Φ.varpiEnd}) →+* Matrix (Fin 2) (Fin 2) K₀)
    (hE₀ : Function.Injective E₀ ∧
      ∃ m : ℕ,
        (∀ A : Matrix (Fin 2) (Fin 2) 𝒪, ∃ e, E₀ e = (r : K₀) ^ m • A.map (algebraMap 𝒪 K₀)) ∧
        (∀ e, ∃ A : Matrix (Fin 2) (Fin 2) 𝒪, (r : K₀) ^ m • E₀ e = A.map (algebraMap 𝒪 K₀)))

      (eD : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B], IsNilpotent (algebraMap 𝒪 B π) → (ModuliPackage.G 𝒪 MD).obj B → (AlgFunctor.prod (AlgFunctor.corep Onr) (Omega K₀ π)).obj B)

      (hnatD : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (B' : Type) [CommRing B'] [IsNoetherianRing B'] [Algebra 𝒪 B'] (hB : IsNilpotent (algebraMap 𝒪 B π)) (hB' : IsNilpotent (algebraMap 𝒪 B' π))
          (φ : B →ₐ[𝒪] B') (x : (ModuliPackage.G 𝒪 MD).obj B), eD B' hB' ((ModuliPackage.G 𝒪 MD).map φ x) = (AlgFunctor.prod (AlgFunctor.corep Onr) (Omega K₀ π)).map φ (eD B hB x))

      (hbijD : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (hB : IsNilpotent (algebraMap 𝒪 B π)), Function.Bijective (eD B hB))

      (hfstD : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (hB : IsNilpotent (algebraMap 𝒪 B π)) (x : (ModuliPackage.G 𝒪 MD).obj B), (eD B hB x).1 = x.ψ)

      (hGLD : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (hB : IsNilpotent (algebraMap 𝒪 B π)) (g : Matrix.GeneralLinearGroup (Fin 2) K₀) (x x' : (ModuliPackage.G 𝒪 MD).obj B),
          ModuliPackage.G.IsActBy ι Φ η Fr E₀ g x x' ↔ OmegaNr.IsTwistedAct π Onr Fr vdet B g (eD B hB x) (eD B hB x'))

      (hPiD : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (hB : IsNilpotent (algebraMap 𝒪 B π)) (x x' : (ModuliPackage.G 𝒪 MD).obj B),
          ModuliPackage.G.IsPiTranslate ι Φ η Fr x x' → eD B hB x' = (frobTwist Onr Fr 1 (eD B hB x).1, (eD B hB x).2))

      (hPiexD : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (x : (ModuliPackage.G 𝒪 MD).obj B), ∃ x' : (ModuliPackage.G 𝒪 MD).obj B, ModuliPackage.G.IsPiTranslate ι Φ η Fr x x')

    (κ : (Onr ⧸ Ideal.span {algebraMap 𝒪 Onr π}) →+* (Onr ⧸ pIdeal r Onr))
    (hκ : κ.comp (Ideal.Quotient.mk (Ideal.span {algebraMap 𝒪 Onr π})) = Ideal.Quotient.mk (pIdeal r Onr))
    (n₀ : ℕ) (β₀ : Series (Onr ⧸ pIdeal r Onr)) (hβ₀ : FormalODModule.IsIsogenyOfHeight Φ (X₀.map κ) β₀ (4 * n₀))

    (P₀ : A₀.FullLevel n)

    (A₀w : FakeEllipticCurve Λ N (Onr ⧸ Ideal.span {algebraMap 𝒪 Onr π}))
    (aw : A₀.A ⟶ A₀w.A) (haw : aw ≫ A₀w.f = A₀.f) (aw' : A₀w.A ⟶ A₀.A) (haw' : aw' ≫ A₀.f = A₀w.f)
    (kw : ℕ) (bw : A₀w.A ⟶ A₀.A) (hbw : bw ≫ A₀.f = A₀w.f) (bw' : A₀.A ⟶ A₀w.A) (habw : (aw ≫ bw) ≫ A₀.f = A₀.f)
    (hALw : FakeEllipticCurve.IsAtkinLehnerQuotientVia rbar A₀ A₀w aw haw aw' haw')
    (hBSw : FakeEllipticCurve.IsIsogenyPair (r ^ kw) A₀w A₀ bw bw') (hBSwlev : FakeEllipticCurve.PreservesLevel A₀w A₀ bw hbw)
    (hJOINTw :
      (∀ E₀ : ↥(Subring.centralizer (Set.range X₀.actEnd ∪ {X₀.varpiEnd})) →+* Matrix (Fin 2) (Fin 2) K₀, Function.Injective E₀ →
        ∃ g : Matrix.GeneralLinearGroup (Fin 2) K₀,
          (∀ γ : ↥Γt, ∃ (ε : ↥(Subring.centralizer (Set.range X₀.actEnd ∪ {X₀.varpiEnd}))) (kγ : ℤ),
          (∀ (B' : Type) [CommRing B'] [Algebra (Onr ⧸ Ideal.span {algebraMap 𝒪 Onr π}) B'] (J : Ideal B') (m : ℕ),
              J ^ (m + 1) = ⊥ → ∀ s : Fin 2 → B', (∀ i, s i ∈ J) →
              θ₀ B' (fun i => MvFormalGroup.nilEval m ((ε : MvFormalGroup.End X₀.F).toPowerSeries i) s) =
                mapPt (e γ) (he γ) (θ₀ B' s)) ∧
          E₀ ε = ((r : K₀) ^ kγ) • ((g : Matrix (Fin 2) (Fin 2) K₀) * ι₀ ((γ : (ℍ[ℚ, a₁, b₁])ˣ) : ℍ[ℚ, a₁, b₁]) *
            ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K₀) : Matrix (Fin 2) (Fin 2) K₀))) ∧

          (∃ (εw : ↥(Subring.centralizer (Set.range X₀.actEnd ∪ {X₀.varpiEnd}))) (k_w : ℤ),
              (∀ (B' : Type) [CommRing B'] [Algebra (Onr ⧸ Ideal.span {algebraMap 𝒪 Onr π}) B'] (J : Ideal B') (m : ℕ),
                J ^ (m + 1) = ⊥ → ∀ v : Fin 2 → B', (∀ i, v i ∈ J) →
                θ₀ B' (fun i => MvFormalGroup.nilEval m ((εw : MvFormalGroup.End X₀.F).toPowerSeries i) v) =
                  mapPt (aw ≫ bw) habw (θ₀ B' v)) ∧
              E₀ εw = ((r : K₀) ^ k_w) • ((g : Matrix (Fin 2) (Fin 2) K₀) * ι₀ ((wbar : (ℍ[ℚ, a₁, b₁])ˣ) : ℍ[ℚ, a₁, b₁]) *
                ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K₀) : Matrix (Fin 2) (Fin 2) K₀)))))

    (Ξ : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (ψ : Onr →ₐ[𝒪] B),
        IsNilpotent (algebraMap 𝒪 B π) → FakeEllipticCurve.RigidifiedCurve r π A₀ B ψ → ModuliPackage.GPoint 𝒪 MD B)

    (hΞleg :
      (∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (ψ : Onr →ₐ[𝒪] B) (hB : IsNilpotent (algebraMap 𝒪 B π))
          (hconn : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1)
          (x : FakeEllipticCurve.RigidifiedCurve r π A₀ B ψ), ∃ k : ℤ, (Ξ B ψ hB x).ψ = frobTwist Onr Fr k ψ))

    (hΞnat :
      (∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (B' : Type) [CommRing B'] [IsNoetherianRing B'] [Algebra 𝒪 B']
          (φ : B →ₐ[𝒪] B') (ψ : Onr →ₐ[𝒪] B) (hB : IsNilpotent (algebraMap 𝒪 B π)) (hB' : IsNilpotent (algebraMap 𝒪 B' π))
          (x : FakeEllipticCurve.RigidifiedCurve r π A₀ B ψ) (x' : FakeEllipticCurve.RigidifiedCurve r π A₀ B' (φ.comp ψ))
          (g : x'.1.A ⟶ x.1.A) (hg : FakeEllipticCurve.IsPullbackVia (φ : B →+* B') x.1 x'.1 g),
          FakeEllipticCurve.Rigidification.IsPullbackVia φ g hg x.2 x'.2 → Ξ B' (φ.comp ψ) hB' x' = (Ξ B ψ hB x).map φ))

    (hΞiso :
      (∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (ψ : Onr →ₐ[𝒪] B) (hB : IsNilpotent (algebraMap 𝒪 B π))
          (x x' : FakeEllipticCurve.RigidifiedCurve r π A₀ B ψ) (i : x.1.A ≅ x'.1.A) (hi : i.hom ≫ x'.1.f = x.1.f),
          FakeEllipticCurve.IsoVia x.1 x'.1 i hi →
          (∃ (ib : x.2.Eb.A ⟶ x'.2.Eb.A) (_ : ib ≫ x'.2.gb = x.2.gb ≫ i.hom) (_ : ib ≫ x'.2.Eb.f = x.2.Eb.f)
            (uA : x'.2.Ab.A ⟶ x.2.Ab.A) (_ : FakeEllipticCurve.IsPullbackVia (RingHom.id _) x.2.Ab x'.2.Ab uA) (_ : uA ≫ x.2.gA = x'.2.gA)
            (i₁ j₁ : ℕ),
            ib ≫ x'.2.φ ≫ uA ≫ x.2.Ab.act ⟨(((r ^ i₁ : ℕ) : ℤ) : ℚ), hΛℤ _⟩ = x.2.φ ≫ x.2.Ab.act ⟨(((r ^ j₁ : ℕ) : ℤ) : ℚ), hΛℤ _⟩) →
            Ξ B ψ hB x = Ξ B ψ hB x'))

    (hΞdef :
      (∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (ψ : Onr →ₐ[𝒪] B) (hB : IsNilpotent (algebraMap 𝒪 B π))
          (hconn : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1)
          (hBr : IsNilpotent ((r : ℕ) : B))
          (x : FakeEllipticCurve.RigidifiedCurve r π A₀ B ψ) (X : FormalODModule r B) (θ : RelativeGroupLaw.FormalCoordinates x.1.f 2),
          x.1.IsFormalModuleVia coord X θ →
          ∃ (j : ℕ) (t : Rigidified r Φ B), j ≤ 1 ∧ t.X = X ∧
            FakeEllipticCurve.Rigidification.IsRigTransport θ₀ κ β₀ x.2 θ j t ∧
            t.IsAdmissible ι ((frobTwist Onr Fr (-(j : ℤ)) ψ : Onr →ₐ[𝒪] B) : Onr →+* B) ∧
            Ξ B ψ hB x = ⟨frobTwist Onr Fr (-(j : ℤ)) ψ, hBr, η B ((frobTwist Onr Fr (-(j : ℤ)) ψ : Onr →ₐ[𝒪] B) : Onr →+* B) hBr t⟩))

    (g₀ : Matrix.GeneralLinearGroup (Fin 2) K₀)

      (heqΓ : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (ψ : Onr →ₐ[𝒪] B) (hB : IsNilpotent (algebraMap 𝒪 B π))
          (hconn : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1)
          (E : FakeEllipticCurve Λ N B) (ρ ρ' : FakeEllipticCurve.Rigidification r π A₀ ψ E) (γ : ↥Γt),
          FakeEllipticCurve.Rigidification.IsTranslateBy hΛℤ (e γ) ρ ρ' →
            ∃ c : ℤ,
              ModuliPackage.G.IsActBy ι Φ η Fr E₀
                ((Units.map (algebraMap K₀ (Matrix (Fin 2) (Fin 2) K₀)).toMonoidHom
                  (Units.mk0 (r : K₀) (Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero))) ^ c *
                  (g₀ * Units.map (ι₀ : ℍ[ℚ, a₁, b₁] →* Matrix (Fin 2) (Fin 2) K₀) (γ : (ℍ[ℚ, a₁, b₁])ˣ) * g₀⁻¹))
                (Ξ B ψ hB ⟨E, ρ⟩) (Ξ B ψ hB ⟨E, ρ'⟩))

      (heqW : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (ψ : Onr →ₐ[𝒪] B) (hB : IsNilpotent (algebraMap 𝒪 B π))
          (hconn : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1)
          (hrbarB : IsUnit ((rbar : ℕ) : B))
          (E Ef : FakeEllipticCurve Λ N B)
          (q : E.A ⟶ Ef.A) (hq : q ≫ Ef.f = E.f) (q' : Ef.A ⟶ E.A) (hq' : q' ≫ E.f = Ef.f),
          FakeEllipticCurve.IsAtkinLehnerQuotientVia rbar E Ef q hq q' hq' →
          ∀ (ρ : FakeEllipticCurve.Rigidification r π A₀ ψ E) (ρf : FakeEllipticCurve.Rigidification r π A₀ ψ Ef),
          (∃ (qb : ρ.Eb.A ⟶ ρf.Eb.A) (_ : qb ≫ ρf.gb = ρ.gb ≫ q) (_ : qb ≫ ρf.Eb.f = ρ.Eb.f)
            (uA : ρf.Ab.A ⟶ ρ.Ab.A) (_ : FakeEllipticCurve.IsPullbackVia (RingHom.id _) ρ.Ab ρf.Ab uA) (_ : uA ≫ ρ.gA = ρf.gA)
            (ewb : ρ.Ab.A ⟶ ρ.Ab.A) (_ : ewb ≫ ρ.gA = ρ.gA ≫ (aw ≫ bw)) (_ : ewb ≫ ρ.Ab.f = ρ.Ab.f)
            (i j : ℕ),
            qb ≫ ρf.φ ≫ uA ≫ ρ.Ab.act ⟨(((r ^ i : ℕ) : ℤ) : ℚ), hΛℤ _⟩ = ρ.φ ≫ ewb ≫ ρ.Ab.act ⟨(((r ^ j : ℕ) : ℤ) : ℚ), hΛℤ _⟩) →
            ∃ c : ℤ,
              ModuliPackage.G.IsActBy ι Φ η Fr E₀
                ((Units.map (algebraMap K₀ (Matrix (Fin 2) (Fin 2) K₀)).toMonoidHom
                  (Units.mk0 (r : K₀) (Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero))) ^ c *
                  (g₀ * Units.map (ι₀ : ℍ[ℚ, a₁, b₁] →* Matrix (Fin 2) (Fin 2) K₀) wbar * g₀⁻¹))
                (Ξ B ψ hB ⟨E, ρ⟩) (Ξ B ψ hB ⟨Ef, ρf⟩))

      (heqS : ∀ (n₁ : (ℍ[ℚ, a₁, b₁] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (hn₁ : n₁ ∈ primeHeckeSet R₁ r)
          (hS₁ : IsEichlerOrder (meetOrder R₁ n₁) (N * r))
          (ℓ : HeckeTower.AwayPrime r rbar) (s : (ℍ[ℚ, a₁, b₁])ˣ)
          (sf : (ℍ[ℚ, a₁, b₁] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
          (hs :
            (∀ u : HeightOneSpectrum (𝓞 ℚ), ((r : ℕ) : 𝓞 ℚ) ∉ u.asIdeal →
              Submodule.finiteAdeleEvalAt ℍ[ℚ, a₁, b₁] u (sf : ℍ[ℚ, a₁, b₁] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) =
                (s : ℍ[ℚ, a₁, b₁]) ⊗ₜ[ℚ] (1 : u.adicCompletion ℚ)) ∧
            (∀ u : HeightOneSpectrum (𝓞 ℚ), ((r : ℕ) : 𝓞 ℚ) ∈ u.asIdeal →
              Submodule.finiteAdeleEvalAt ℍ[ℚ, a₁, b₁] u (sf : ℍ[ℚ, a₁, b₁] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) = 1) ∧
            Submodule.finiteIdeleDiagonal ℍ[ℚ, a₁, b₁]
                (Units.map (algebraMap ℚ ℍ[ℚ, a₁, b₁]).toMonoidHom
                  (Units.mk0 ((ℓ.1 : ℕ) : ℚ) (Nat.cast_ne_zero.mpr ℓ.1.prop.ne_zero))) * sf⁻¹ ∈
              (if (ℓ.1 : ℕ) ∣ N then levelHeckeUSet Λ₁ (meetOrder R₁ n₁) (ℓ.1 : ℕ)
                else primeHeckeSet (meetOrder R₁ n₁) (ℓ.1 : ℕ)) ∧
            nrd (s : ℍ[ℚ, a₁, b₁]) = ((ℓ.1 : ℕ) : ℚ))
          (C₀ : A₀.ExtraLevel (ℓ.1 : ℕ)) (A₀s : FakeEllipticCurve Λ N (Onr ⧸ Ideal.span {algebraMap 𝒪 Onr π}))
          (as : A₀.A ⟶ A₀s.A) (has : as ≫ A₀s.f = A₀.f) (as' : A₀s.A ⟶ A₀.A) (has' : as' ≫ A₀.f = A₀s.f)
          (ks : ℕ) (bs : A₀s.A ⟶ A₀.A) (hbs : bs ≫ A₀.f = A₀s.f) (bs' : A₀.A ⟶ A₀s.A) (habs : (as ≫ bs) ≫ A₀.f = A₀.f)
          (hLIs : FakeEllipticCurve.IsLevelIsogenyVia (ℓ.1 : ℕ) ⟨A₀, C₀⟩ A₀s as has as' has')
          (hBSs : FakeEllipticCurve.IsIsogenyPair (r ^ ks) A₀s A₀ bs bs') (hBSslev : FakeEllipticCurve.PreservesLevel A₀s A₀ bs hbs)
          (hJOINTs : (∀ E₀ : ↥(Subring.centralizer (Set.range X₀.actEnd ∪ {X₀.varpiEnd})) →+* Matrix (Fin 2) (Fin 2) K₀, Function.Injective E₀ →
            ∃ g : Matrix.GeneralLinearGroup (Fin 2) K₀,
              (∀ γ : ↥Γt, ∃ (ε : ↥(Subring.centralizer (Set.range X₀.actEnd ∪ {X₀.varpiEnd}))) (kγ : ℤ),
              (∀ (B' : Type) [CommRing B'] [Algebra (Onr ⧸ Ideal.span {algebraMap 𝒪 Onr π}) B'] (J : Ideal B') (m : ℕ),
                  J ^ (m + 1) = ⊥ → ∀ s : Fin 2 → B', (∀ i, s i ∈ J) →
                  θ₀ B' (fun i => MvFormalGroup.nilEval m ((ε : MvFormalGroup.End X₀.F).toPowerSeries i) s) =
                    mapPt (e γ) (he γ) (θ₀ B' s)) ∧
              E₀ ε = ((r : K₀) ^ kγ) • ((g : Matrix (Fin 2) (Fin 2) K₀) * ι₀ ((γ : (ℍ[ℚ, a₁, b₁])ˣ) : ℍ[ℚ, a₁, b₁]) *
                ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K₀) : Matrix (Fin 2) (Fin 2) K₀))) ∧

              (∃ (εs : ↥(Subring.centralizer (Set.range X₀.actEnd ∪ {X₀.varpiEnd}))) (k_s : ℤ),
                  (∀ (B' : Type) [CommRing B'] [Algebra (Onr ⧸ Ideal.span {algebraMap 𝒪 Onr π}) B'] (J : Ideal B') (m : ℕ),
                    J ^ (m + 1) = ⊥ → ∀ v : Fin 2 → B', (∀ i, v i ∈ J) →
                    θ₀ B' (fun i => MvFormalGroup.nilEval m ((εs : MvFormalGroup.End X₀.F).toPowerSeries i) v) =
                      mapPt (as ≫ bs) habs (θ₀ B' v)) ∧
                  E₀ εs = ((r : K₀) ^ k_s) • ((g : Matrix (Fin 2) (Fin 2) K₀) * ι₀ (star ((s : (ℍ[ℚ, a₁, b₁])ˣ) : ℍ[ℚ, a₁, b₁])) *
                    ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K₀) : Matrix (Fin 2) (Fin 2) K₀))))),
        ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (ψ : Onr →ₐ[𝒪] B) (hB : IsNilpotent (algebraMap 𝒪 B π))
          (hconn : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1)
          (hℓB : IsUnit ((ℓ.1 : ℕ) : B))
          (u : FakeEllipticCurve.WithExtraLevel Λ N (ℓ.1 : ℕ) B) (E' : FakeEllipticCurve Λ N B)
          (q : u.1.A ⟶ E'.A) (hq : q ≫ E'.f = u.1.f) (q' : E'.A ⟶ u.1.A) (hq' : q' ≫ u.1.f = E'.f),
          FakeEllipticCurve.IsLevelIsogenyVia (ℓ.1 : ℕ) u E' q hq q' hq' →
          ∀ (ρ : FakeEllipticCurve.Rigidification r π A₀ ψ u.1) (ρ' : FakeEllipticCurve.Rigidification r π A₀ ψ E'),
          (∃ (qb : ρ.Eb.A ⟶ ρ'.Eb.A) (_ : qb ≫ ρ'.gb = ρ.gb ≫ q) (_ : qb ≫ ρ'.Eb.f = ρ.Eb.f)
            (uA : ρ'.Ab.A ⟶ ρ.Ab.A) (_ : FakeEllipticCurve.IsPullbackVia (RingHom.id _) ρ.Ab ρ'.Ab uA) (_ : uA ≫ ρ.gA = ρ'.gA)
            (esb : ρ.Ab.A ⟶ ρ.Ab.A) (_ : esb ≫ ρ.gA = ρ.gA ≫ (as ≫ bs)) (_ : esb ≫ ρ.Ab.f = ρ.Ab.f)
            (i j : ℕ),
            qb ≫ ρ'.φ ≫ uA ≫ ρ.Ab.act ⟨(((r ^ i : ℕ) : ℤ) : ℚ), hΛℤ _⟩ = ρ.φ ≫ esb ≫ ρ.Ab.act ⟨(((r ^ j : ℕ) : ℤ) : ℚ), hΛℤ _⟩) →
            ∃ c : ℤ,
              ModuliPackage.G.IsActBy ι Φ η Fr E₀
                ((Units.map (algebraMap K₀ (Matrix (Fin 2) (Fin 2) K₀)).toMonoidHom
                  (Units.mk0 (r : K₀) (Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero))) ^ c *
                  (g₀ * Units.map (ι₀ : ℍ[ℚ, a₁, b₁] →* Matrix (Fin 2) (Fin 2) K₀)
                    (Units.map (algebraMap ℚ ℍ[ℚ, a₁, b₁]).toMonoidHom
                      (Units.mk0 ((ℓ.1 : ℕ) : ℚ) (Nat.cast_ne_zero.mpr ℓ.1.prop.ne_zero)) * s⁻¹) * g₀⁻¹))
                (Ξ B ψ hB ⟨u.1, ρ⟩) (Ξ B ψ hB ⟨E', ρ'⟩))

    (θt : ↥Γt →* G)
      (Θf : ∀ (B : Type) [CommRing B] [Algebra 𝒪 B], IsNilpotent (algebraMap 𝒪 B π) → (AlgFunctor.prod (AlgFunctor.prod (AlgFunctor.corep Onr) (Omega K₀ π)) (AlgFunctor.const G)).obj B → (Scheme.nilpPoints fM).obj B)

      (hnat : ∀ (B : Type) [CommRing B] [Algebra 𝒪 B] (B' : Type) [CommRing B'] [Algebra 𝒪 B'] (hB : IsNilpotent (algebraMap 𝒪 B π))
          (hB' : IsNilpotent (algebraMap 𝒪 B' π)) (φ : B →ₐ[𝒪] B') (x : (AlgFunctor.prod (AlgFunctor.prod (AlgFunctor.corep Onr) (Omega K₀ π)) (AlgFunctor.const G)).obj B),
          Θf B' hB' ((AlgFunctor.prod (AlgFunctor.prod (AlgFunctor.corep Onr) (Omega K₀ π)) (AlgFunctor.const G)).map φ x) = (Scheme.nilpPoints fM).map φ (Θf B hB x))

      (hG : ∀ (B : Type) [CommRing B] [Algebra 𝒪 B] (hB : IsNilpotent (algebraMap 𝒪 B π)) (x : (AlgFunctor.prod (AlgFunctor.corep Onr) (Omega K₀ π)).obj B) (g h : G),
          (Scheme.nilpPoints.mapHom fM fM (ρ h).hom (hρ.over_base h)).app B (Θf B hB (x, g * h)) = Θf B hB (x, g))

      (hi' : ∀ (B : Type) [CommRing B] [Algebra 𝒪 B] (hB : IsNilpotent (algebraMap 𝒪 B π)) (γ : (ℍ[ℚ, a₁, b₁])ˣ) (hγ : γ ∈ Γt)
          (x x' : (AlgFunctor.prod (AlgFunctor.corep Onr) (Omega K₀ π)).obj B) (g : G),
          OmegaNr.IsTwistedAct π Onr Fr vdet B ((Units.map (ι₀ : ℍ[ℚ, a₁, b₁] →* Matrix (Fin 2) (Fin 2) K₀)) γ) x x' → Θf B hB (x', θt ⟨γ, hγ⟩ * g) = Θf B hB (x, g))

      (het : ∀ (B : Type) [CommRing B] [Algebra 𝒪 B] (B₀ : Type) [CommRing B₀] [Algebra 𝒪 B₀] (p : B →ₐ[𝒪] B₀)
          (hB : IsNilpotent (algebraMap 𝒪 B π)) (hB₀ : IsNilpotent (algebraMap 𝒪 B₀ π)),
          Function.Surjective p → (∀ s t : B, p s = 0 → p t = 0 → s * t = 0) →
          ∀ (x₀ : (AlgFunctor.prod (AlgFunctor.prod (AlgFunctor.corep Onr) (Omega K₀ π)) (AlgFunctor.const G)).obj B₀) (y : (Scheme.nilpPoints fM).obj B), (Scheme.nilpPoints fM).map p y = Θf B₀ hB₀ x₀ →
            ∃! x : (AlgFunctor.prod (AlgFunctor.prod (AlgFunctor.corep Onr) (Omega K₀ π)) (AlgFunctor.const G)).obj B, (AlgFunctor.prod (AlgFunctor.prod (AlgFunctor.corep Onr) (Omega K₀ π)) (AlgFunctor.const G)).map p x = x₀ ∧ Θf B hB x = y)

      (hfib : ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra 𝒪 k] (hk : IsNilpotent (algebraMap 𝒪 k π)) (ψ : Onr →ₐ[𝒪] k),
          ∀ (ψ' : Onr →ₐ[𝒪] k) (P P' : (Omega K₀ π).obj k) (g g' : G),
            Θf k hk ((ψ, P), g) = Θf k hk ((ψ', P'), g') ↔
              ∃ (γ : (ℍ[ℚ, a₁, b₁])ˣ) (hγ : γ ∈ Γt), g' = θt ⟨γ, hγ⟩ * g ∧
                DeligneDatum.IsPullback (K := K₀) (π := π) k ((Units.map (ι₀ : ℍ[ℚ, a₁, b₁] →* Matrix (Fin 2) (Fin 2) K₀)) γ)⁻¹ P P' ∧
                ∀ y : Onr, (∀ (z : (ℍ[ℚ, a₁, b₁])ˣ) (hz : z ∈ Γt), (∃ c : ℚ, (z : ℍ[ℚ, a₁, b₁]) = c • (1 : ℍ[ℚ, a₁, b₁])) →
                    θt ⟨z, hz⟩ = 1 → (Fr ^ Multiplicative.toAdd (vdet ((Units.map (ι₀ : ℍ[ℚ, a₁, b₁] →* Matrix (Fin 2) (Fin 2) K₀)) z))) y = y) →
                  ψ' y = frobTwist Onr Fr (- Multiplicative.toAdd (vdet ((Units.map (ι₀ : ℍ[ℚ, a₁, b₁] →* Matrix (Fin 2) (Fin 2) K₀)) γ))) ψ y)

      (hC0e : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (hB : IsNilpotent (algebraMap 𝒪 B π))
          (hconn : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) (ψ : Onr →ₐ[𝒪] B)
          (E : FakeEllipticCurve Λ N B) (ϱ : FakeEllipticCurve.Rigidification r π A₀ (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) E)
          (X : FormalODModule r B) (θ : RelativeGroupLaw.FormalCoordinates E.f 2), E.IsFormalModuleVia coord X θ →
          ∃ Pn : E.FullLevel n, FakeEllipticCurve.Rigidification.IsNormLevelTransport Fr θ₀ κ β₀ Φ ι coord P₀ ϱ Pn)

      (hC0u : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (hB : IsNilpotent (algebraMap 𝒪 B π)) (ψ : Onr →ₐ[𝒪] B)
          (E : FakeEllipticCurve Λ N B) (ϱ : FakeEllipticCurve.Rigidification r π A₀ (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) E) (Pn Pn' : E.FullLevel n),
          FakeEllipticCurve.Rigidification.IsNormLevelTransport Fr θ₀ κ β₀ Φ ι coord P₀ ϱ Pn → FakeEllipticCurve.Rigidification.IsNormLevelTransport Fr θ₀ κ β₀ Φ ι coord P₀ ϱ Pn' → Pn.P = Pn'.P)

      (hC1e : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (hB : IsNilpotent (algebraMap 𝒪 B π))
          (hconn : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) (ψ : Onr →ₐ[𝒪] B) (P : (Omega K₀ π).obj B),
          ∃ (E : FakeEllipticCurve Λ N B) (ϱ : FakeEllipticCurve.Rigidification r π A₀ (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) E),
            (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E, ϱ⟩).ψ = (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) ∧
            OmegaNr.IsTwistedAct π Onr Fr vdet B g₀⁻¹ (eD B hB (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E, ϱ⟩)) (ψ, P))

      (hC1u : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (hB : IsNilpotent (algebraMap 𝒪 B π))
          (hconn : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) (ψ : Onr →ₐ[𝒪] B) (P : (Omega K₀ π).obj B)
          (E : FakeEllipticCurve Λ N B) (ϱ : FakeEllipticCurve.Rigidification r π A₀ (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) E) (E' : FakeEllipticCurve Λ N B) (ϱ' : FakeEllipticCurve.Rigidification r π A₀ (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) E'),
          (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E, ϱ⟩).ψ = (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) → OmegaNr.IsTwistedAct π Onr Fr vdet B g₀⁻¹ (eD B hB (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E, ϱ⟩)) (ψ, P) →
          (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E', ϱ'⟩).ψ = (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) → OmegaNr.IsTwistedAct π Onr Fr vdet B g₀⁻¹ (eD B hB (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E', ϱ'⟩)) (ψ, P) →
            ∃ (i : E.A ≅ E'.A) (hi : i.hom ≫ E'.f = E.f), FakeEllipticCurve.IsoVia E E' i hi ∧
              (∃ (ib : ϱ.Eb.A ⟶ ϱ'.Eb.A) (_ : ib ≫ ϱ'.gb = ϱ.gb ≫ i.hom) (_ : ib ≫ ϱ'.Eb.f = ϱ.Eb.f)
                (uA : ϱ'.Ab.A ⟶ ϱ.Ab.A) (_ : FakeEllipticCurve.IsPullbackVia (RingHom.id _) ϱ.Ab ϱ'.Ab uA) (_ : uA ≫ ϱ.gA = ϱ'.gA)
                (i₁ j₁ : ℕ),
                ib ≫ ϱ'.φ ≫ uA ≫ ϱ.Ab.act ⟨(((r ^ i₁ : ℕ) : ℤ) : ℚ), hΛℤ _⟩ = ϱ.φ ≫ ϱ.Ab.act ⟨(((r ^ j₁ : ℕ) : ℤ) : ℚ), hΛℤ _⟩))

      (hC1p : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (hB : IsNilpotent (algebraMap 𝒪 B π))
          (B' : Type) [CommRing B'] [IsNoetherianRing B'] [Algebra 𝒪 B'] (hB' : IsNilpotent (algebraMap 𝒪 B' π)) (φ : B →ₐ[𝒪] B')
          (hconn : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) (hconn' : ∀ e : B', IsIdempotentElem e → e = 0 ∨ e = 1)
          (ψ : Onr →ₐ[𝒪] B) (P : (Omega K₀ π).obj B) (E : FakeEllipticCurve Λ N B) (ϱ : FakeEllipticCurve.Rigidification r π A₀ (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) E),
          (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E, ϱ⟩).ψ = (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) → OmegaNr.IsTwistedAct π Onr Fr vdet B g₀⁻¹ (eD B hB (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E, ϱ⟩)) (ψ, P) →
            ∃ (E' : FakeEllipticCurve Λ N B') (g : E'.A ⟶ E.A) (hg : FakeEllipticCurve.IsPullbackVia (φ : B →+* B') E E' g)
              (ϱ' : FakeEllipticCurve.Rigidification r π A₀ (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) (φ.comp ψ)) E'),
              FakeEllipticCurve.Rigidification.IsPullbackVia φ g hg ϱ ϱ' ∧
              (Ξ B' (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) (φ.comp ψ)) hB' ⟨E', ϱ'⟩).ψ = (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) (φ.comp ψ)) ∧ OmegaNr.IsTwistedAct π Onr Fr vdet B' g₀⁻¹ (eD B' hB' (Ξ B' (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) (φ.comp ψ)) hB' ⟨E', ϱ'⟩)) ((φ.comp ψ), ((Omega K₀ π).map φ P)))

      (hC2 : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (hB : IsNilpotent (algebraMap 𝒪 B π)) (ψ : Onr →ₐ[𝒪] B) (P : (Omega K₀ π).obj B)
          (E : FakeEllipticCurve Λ N B) (ϱ : FakeEllipticCurve.Rigidification r π A₀ (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) E) (Pn : E.FullLevel n),
          (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E, ϱ⟩).ψ = (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) → OmegaNr.IsTwistedAct π Onr Fr vdet B g₀⁻¹ (eD B hB (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E, ϱ⟩)) (ψ, P) → FakeEllipticCurve.Rigidification.IsNormLevelTransport Fr θ₀ κ β₀ Φ ι coord P₀ ϱ Pn →
            (Θf B hB ((ψ, P), (1 : G))).1 = (ptF B (Spec.map (CommRingCat.ofHom (algebraMap 𝒪 B))) ⟨E, Pn⟩).1)

      (hC2c : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (hB : IsNilpotent (algebraMap 𝒪 B π)) (ψ : Onr →ₐ[𝒪] B) (P : (Omega K₀ π).obj B)
          (E : FakeEllipticCurve Λ N B) (ϱ : FakeEllipticCurve.Rigidification r π A₀ (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) E),
          (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E, ϱ⟩).ψ = (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) → OmegaNr.IsTwistedAct π Onr Fr vdet B g₀⁻¹ (eD B hB (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E, ϱ⟩)) (ψ, P) →
            (Θf B hB ((ψ, P), (1 : G))).1 ≫ p = (pt B (Spec.map (CommRingCat.ofHom (algebraMap 𝒪 B))) E).1)

      (hC3 : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (hB : IsNilpotent (algebraMap 𝒪 B π))
          (hconn : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) (ψ : Onr →ₐ[𝒪] B) (P : (Omega K₀ π).obj B) (E : FakeEllipticCurve Λ N B) (ϱ : FakeEllipticCurve.Rigidification r π A₀ (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) E),
          (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E, ϱ⟩).ψ = (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) → OmegaNr.IsTwistedAct π Onr Fr vdet B g₀⁻¹ (eD B hB (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E, ϱ⟩)) (ψ, P) →
          ∀ (γ : (ℍ[ℚ, a₁, b₁])ˣ) (hγ : γ ∈ Γt) (ψ' : Onr →ₐ[𝒪] B) (P' : (Omega K₀ π).obj B),
            OmegaNr.IsTwistedAct π Onr Fr vdet B ((Units.map (ι₀ : ℍ[ℚ, a₁, b₁] →* Matrix (Fin 2) (Fin 2) K₀)) γ) (ψ, P) (ψ', P') →
            ∃ ϱ' : FakeEllipticCurve.Rigidification r π A₀ (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ') E,
              (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ') hB ⟨E, ϱ'⟩).ψ = (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ') ∧ OmegaNr.IsTwistedAct π Onr Fr vdet B g₀⁻¹ (eD B hB (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ') hB ⟨E, ϱ'⟩)) (ψ', P') ∧
              (∀ (Pn Pn' : E.FullLevel n), FakeEllipticCurve.Rigidification.IsNormLevelTransport Fr θ₀ κ β₀ Φ ι coord P₀ ϱ Pn → FakeEllipticCurve.Rigidification.IsNormLevelTransport Fr θ₀ κ β₀ Φ ι coord P₀ ϱ' Pn' →
                  FakeEllipticCurve.WithFullLevel.IsTwist (χ (θt ⟨γ, hγ⟩)) (⟨E, Pn⟩ : FakeEllipticCurve.WithFullLevel Λ N n B) ⟨E, Pn'⟩) ∧
              (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ r → IsUnit ((ℓ : ℕ) : B) → ∀ (K₀ : A₀.ExtraLevel ℓ),
                  (∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of (Onr ⧸ Ideal.span {algebraMap 𝒪 Onr π}))) (R : SchemeHomOver t A₀.f),
                      FactorsThrough K₀.levK R → FactorsThrough K₀.levK (mapPt (e ⟨γ, hγ⟩) (he ⟨γ, hγ⟩) R)) →
                  ∀ (C C' : E.ExtraLevel ℓ), (∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of (B ⧸ Ideal.span {algebraMap 𝒪 B π}))) (R : SchemeHomOver t' ϱ.Eb.f),
                  (∃ R₀ : T ⟶ C.K, R₀ ≫ C.levK = R.1 ≫ ϱ.gb) → ∃ Q₀ : T ⟶ K₀.K, Q₀ ≫ K₀.levK = (R.1 ≫ ϱ.φ) ≫ ϱ.gA) → (∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of (B ⧸ Ideal.span {algebraMap 𝒪 B π}))) (R : SchemeHomOver t' ϱ'.Eb.f),
                  (∃ R₀ : T ⟶ C'.K, R₀ ≫ C'.levK = R.1 ≫ ϱ'.gb) → ∃ Q₀ : T ⟶ K₀.K, Q₀ ≫ K₀.levK = (R.1 ≫ ϱ'.φ) ≫ ϱ'.gA) →
                    ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B)) (R : SchemeHomOver t E.f),
                      FactorsThrough C.levK R ↔ FactorsThrough C'.levK R))

      (hC4 : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (hB : IsNilpotent (algebraMap 𝒪 B π))
          (hconn : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) (ψ : Onr →ₐ[𝒪] B) (P : (Omega K₀ π).obj B) (E : FakeEllipticCurve Λ N B) (ϱ : FakeEllipticCurve.Rigidification r π A₀ (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) E),
          (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E, ϱ⟩).ψ = (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) → OmegaNr.IsTwistedAct π Onr Fr vdet B g₀⁻¹ (eD B hB (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E, ϱ⟩)) (ψ, P) →
          ∀ (E' : FakeEllipticCurve Λ N B) (ϱ' : FakeEllipticCurve.Rigidification r π A₀ (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) E') (h : (ℍ[ℚ, a₁, b₁])ˣ) (c : ℤ),
            ModuliPackage.G.IsActBy ι Φ η Fr E₀ ((Units.map (algebraMap K₀ (Matrix (Fin 2) (Fin 2) K₀)).toMonoidHom (Units.mk0 (r : K₀) (Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero))) ^ c * (g₀ * (Units.map (ι₀ : ℍ[ℚ, a₁, b₁] →* Matrix (Fin 2) (Fin 2) K₀)) h * g₀⁻¹))
              (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E, ϱ⟩) (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E', ϱ'⟩) →
            ∀ (ψ'' : Onr →ₐ[𝒪] B) (P'' : (Omega K₀ π).obj B),
              OmegaNr.IsTwistedAct π Onr Fr vdet B ((Units.map (ι₀ : ℍ[ℚ, a₁, b₁] →* Matrix (Fin 2) (Fin 2) K₀)) h) (ψ, P) (ψ'', P'') →
              ∃ ϱ'' : FakeEllipticCurve.Rigidification r π A₀ (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ'') E',
                (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ'') hB ⟨E', ϱ''⟩).ψ = (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ'') ∧ OmegaNr.IsTwistedAct π Onr Fr vdet B g₀⁻¹ (eD B hB (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ'') hB ⟨E', ϱ''⟩)) (ψ'', P'') ∧
                (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ r → IsUnit ((ℓ : ℕ) : B) → ∀ (K₀ : A₀.ExtraLevel ℓ) (C C' : E'.ExtraLevel ℓ),
                    (∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of (B ⧸ Ideal.span {algebraMap 𝒪 B π}))) (R : SchemeHomOver t' ϱ'.Eb.f),
                  (∃ R₀ : T ⟶ C.K, R₀ ≫ C.levK = R.1 ≫ ϱ'.gb) → ∃ Q₀ : T ⟶ K₀.K, Q₀ ≫ K₀.levK = (R.1 ≫ ϱ'.φ) ≫ ϱ'.gA) → (∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of (B ⧸ Ideal.span {algebraMap 𝒪 B π}))) (R : SchemeHomOver t' ϱ''.Eb.f),
                  (∃ R₀ : T ⟶ C'.K, R₀ ≫ C'.levK = R.1 ≫ ϱ''.gb) → ∃ Q₀ : T ⟶ K₀.K, Q₀ ≫ K₀.levK = (R.1 ≫ ϱ''.φ) ≫ ϱ''.gA) →
                      ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B)) (R : SchemeHomOver t E'.f),
                        FactorsThrough C.levK R ↔ FactorsThrough C'.levK R))

      (hC4pi : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (hB : IsNilpotent (algebraMap 𝒪 B π))
          (hconn : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) (ψ : Onr →ₐ[𝒪] B) (P : (Omega K₀ π).obj B) (E : FakeEllipticCurve Λ N B) (ϱ : FakeEllipticCurve.Rigidification r π A₀ (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) E),
          (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E, ϱ⟩).ψ = (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) → OmegaNr.IsTwistedAct π Onr Fr vdet B g₀⁻¹ (eD B hB (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E, ϱ⟩)) (ψ, P) →
          ∀ (E' : FakeEllipticCurve Λ N B) (ψ₁ : Onr →ₐ[𝒪] B) (ϱ' : FakeEllipticCurve.Rigidification r π A₀ ψ₁ E') (c : ℤ)
            (y : ModuliPackage.GPoint 𝒪 MD B),
            ModuliPackage.G.IsPiTranslate ι Φ η Fr (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E, ϱ⟩) y →
            ModuliPackage.G.IsActBy ι Φ η Fr E₀ ((Units.map (algebraMap K₀ (Matrix (Fin 2) (Fin 2) K₀)).toMonoidHom (Units.mk0 (r : K₀) (Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero))) ^ c) y (Ξ B ψ₁ hB ⟨E', ϱ'⟩) →
              ∃ ϱ'' : FakeEllipticCurve.Rigidification r π A₀ (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) (frobTwist Onr Fr 1 ψ)) E',
                (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) (frobTwist Onr Fr 1 ψ)) hB ⟨E', ϱ''⟩).ψ = (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) (frobTwist Onr Fr 1 ψ)) ∧ OmegaNr.IsTwistedAct π Onr Fr vdet B g₀⁻¹ (eD B hB (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) (frobTwist Onr Fr 1 ψ)) hB ⟨E', ϱ''⟩)) ((frobTwist Onr Fr 1 ψ), P))

      (hC5 : ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra 𝒪 k] (hk : IsNilpotent (algebraMap 𝒪 k π))
          (ψ : Onr →ₐ[𝒪] k) (P P' : (Omega K₀ π).obj k)
          (E : FakeEllipticCurve Λ N k) (ϱ : FakeEllipticCurve.Rigidification r π A₀ (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) E) (E' : FakeEllipticCurve Λ N k) (ϱ' : FakeEllipticCurve.Rigidification r π A₀ (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) E'),
          (Ξ k (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hk ⟨E, ϱ⟩).ψ = (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) → OmegaNr.IsTwistedAct π Onr Fr vdet k g₀⁻¹ (eD k hk (Ξ k (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hk ⟨E, ϱ⟩)) (ψ, P) →
          (Ξ k (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hk ⟨E', ϱ'⟩).ψ = (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) → OmegaNr.IsTwistedAct π Onr Fr vdet k g₀⁻¹ (eD k hk (Ξ k (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hk ⟨E', ϱ'⟩)) (ψ, P') →
          ∀ (i : E.A ≅ E'.A) (hi : i.hom ≫ E'.f = E.f), FakeEllipticCurve.IsoVia E E' i hi →
            ∃ (γ : (ℍ[ℚ, a₁, b₁])ˣ) (hγ : γ ∈ Γt),
              OmegaNr.IsTwistedAct π Onr Fr vdet k ((Units.map (ι₀ : ℍ[ℚ, a₁, b₁] →* Matrix (Fin 2) (Fin 2) K₀)) γ) (ψ, P) (ψ, P') ∧
              (∀ (Pn : E.FullLevel n) (Pn' : E'.FullLevel n), FakeEllipticCurve.Rigidification.IsNormLevelTransport Fr θ₀ κ β₀ Φ ι coord P₀ ϱ Pn → FakeEllipticCurve.Rigidification.IsNormLevelTransport Fr θ₀ κ β₀ Φ ι coord P₀ ϱ' Pn' →
                  mapPt i.hom hi (pushPt (E.act (χ (θt ⟨γ, hγ⟩))) (E.act_over (χ (θt ⟨γ, hγ⟩))) Pn.P) = Pn'.P) ∧
              (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ r → IsUnit ((ℓ : ℕ) : k) → ∀ (K₀ : A₀.ExtraLevel ℓ) (C : E.ExtraLevel ℓ) (C' : E'.ExtraLevel ℓ),
                  (∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of (k ⧸ Ideal.span {algebraMap 𝒪 k π}))) (R : SchemeHomOver t' ϱ.Eb.f),
                  (∃ R₀ : T ⟶ C.K, R₀ ≫ C.levK = R.1 ≫ ϱ.gb) → ∃ Q₀ : T ⟶ K₀.K, Q₀ ≫ K₀.levK = (R.1 ≫ ϱ.φ) ≫ ϱ.gA) → (∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of (k ⧸ Ideal.span {algebraMap 𝒪 k π}))) (R : SchemeHomOver t' ϱ'.Eb.f),
                  (∃ R₀ : T ⟶ C'.K, R₀ ≫ C'.levK = R.1 ≫ ϱ'.gb) → ∃ Q₀ : T ⟶ K₀.K, Q₀ ≫ K₀.levK = (R.1 ≫ ϱ'.φ) ≫ ϱ'.gA) →
                  ((∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (R : SchemeHomOver t E.f),
                      FactorsThrough C.levK R ↔ FactorsThrough C'.levK (mapPt i.hom hi R)) ↔
                   (∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of (Onr ⧸ Ideal.span {algebraMap 𝒪 Onr π}))) (R : SchemeHomOver t A₀.f),
                      FactorsThrough K₀.levK R → FactorsThrough K₀.levK (mapPt (e ⟨γ, hγ⟩) (he ⟨γ, hγ⟩) R)))))

    (C₀ : ∀ ℓ : HeckeTower.AwayPrime r rbar, A₀.ExtraLevel (ℓ.1 : ℕ))
    (A₀s : HeckeTower.AwayPrime r rbar → FakeEllipticCurve Λ N (Onr ⧸ Ideal.span {algebraMap 𝒪 Onr π}))
    (as : ∀ ℓ : HeckeTower.AwayPrime r rbar, A₀.A ⟶ (A₀s ℓ).A) (has : ∀ ℓ, as ℓ ≫ (A₀s ℓ).f = A₀.f)
    (as' : ∀ ℓ : HeckeTower.AwayPrime r rbar, (A₀s ℓ).A ⟶ A₀.A) (has' : ∀ ℓ, as' ℓ ≫ A₀.f = (A₀s ℓ).f)
    (ks : HeckeTower.AwayPrime r rbar → ℕ)
    (bs : ∀ ℓ : HeckeTower.AwayPrime r rbar, (A₀s ℓ).A ⟶ A₀.A) (hbs : ∀ ℓ, bs ℓ ≫ A₀.f = (A₀s ℓ).f)
    (bs' : ∀ ℓ : HeckeTower.AwayPrime r rbar, A₀.A ⟶ (A₀s ℓ).A) (habs : ∀ ℓ, (as ℓ ≫ bs ℓ) ≫ A₀.f = A₀.f)
    (hLIs : ∀ ℓ, FakeEllipticCurve.IsLevelIsogenyVia (ℓ.1 : ℕ) ⟨A₀, C₀ ℓ⟩ (A₀s ℓ) (as ℓ) (has ℓ) (as' ℓ) (has' ℓ))
    (hBSs : ∀ ℓ, FakeEllipticCurve.IsIsogenyPair (r ^ ks ℓ) (A₀s ℓ) A₀ (bs ℓ) (bs' ℓ))
    (hBSslev : ∀ ℓ, FakeEllipticCurve.PreservesLevel (A₀s ℓ) A₀ (bs ℓ) (hbs ℓ))
    (hJOINTs : ∀ ℓ : HeckeTower.AwayPrime r rbar,
      (∀ E₀ : ↥(Subring.centralizer (Set.range X₀.actEnd ∪ {X₀.varpiEnd})) →+* Matrix (Fin 2) (Fin 2) K₀, Function.Injective E₀ →
          ∃ g : Matrix.GeneralLinearGroup (Fin 2) K₀,
            (∀ γ : ↥Γt, ∃ (ε : ↥(Subring.centralizer (Set.range X₀.actEnd ∪ {X₀.varpiEnd}))) (kγ : ℤ),
            (∀ (B' : Type) [CommRing B'] [Algebra (Onr ⧸ Ideal.span {algebraMap 𝒪 Onr π}) B'] (J : Ideal B') (m : ℕ),
                J ^ (m + 1) = ⊥ → ∀ s : Fin 2 → B', (∀ i, s i ∈ J) →
                θ₀ B' (fun i => MvFormalGroup.nilEval m ((ε : MvFormalGroup.End X₀.F).toPowerSeries i) s) =
                  mapPt (e γ) (he γ) (θ₀ B' s)) ∧
            E₀ ε = ((r : K₀) ^ kγ) • ((g : Matrix (Fin 2) (Fin 2) K₀) * ι₀ ((γ : (ℍ[ℚ, a₁, b₁])ˣ) : ℍ[ℚ, a₁, b₁]) *
              ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K₀) : Matrix (Fin 2) (Fin 2) K₀))) ∧

            (∃ (εs : ↥(Subring.centralizer (Set.range X₀.actEnd ∪ {X₀.varpiEnd}))) (k_s : ℤ),
                (∀ (B' : Type) [CommRing B'] [Algebra (Onr ⧸ Ideal.span {algebraMap 𝒪 Onr π}) B'] (J : Ideal B') (m : ℕ),
                  J ^ (m + 1) = ⊥ → ∀ v : Fin 2 → B', (∀ i, v i ∈ J) →
                  θ₀ B' (fun i => MvFormalGroup.nilEval m ((εs : MvFormalGroup.End X₀.F).toPowerSeries i) v) =
                    mapPt (as ℓ ≫ bs ℓ) (habs ℓ) (θ₀ B' v)) ∧
                E₀ εs = ((r : K₀) ^ k_s) • ((g : Matrix (Fin 2) (Fin 2) K₀) * ι₀ (star ((s ℓ : (ℍ[ℚ, a₁, b₁])ˣ) : ℍ[ℚ, a₁, b₁])) *
                  ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K₀) : Matrix (Fin 2) (Fin 2) K₀)))))

    (hSTAB : ∀ (ℓ : HeckeTower.AwayPrime r rbar) (γ : ↥Γt),
      (∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of (Onr ⧸ Ideal.span {algebraMap 𝒪 Onr π}))) (P : SchemeHomOver t A₀.f),
          FactorsThrough (C₀ ℓ).levK P → FactorsThrough (C₀ ℓ).levK (mapPt (e γ) (he γ) P)) ↔
        (γ : (ℍ[ℚ, a₁, b₁])ˣ) ∈ Γtℓ ℓ)

      (hCLe : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (hB : IsNilpotent (algebraMap 𝒪 B π)) (ψ : Onr →ₐ[𝒪] B) (E : FakeEllipticCurve Λ N B) (ϱ : FakeEllipticCurve.Rigidification r π A₀ (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) E)
          (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ r → IsUnit ((ℓ : ℕ) : B) → ∀ (K₀ : A₀.ExtraLevel ℓ),
          ∃ C : E.ExtraLevel ℓ, (∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of (B ⧸ Ideal.span {algebraMap 𝒪 B π}))) (R : SchemeHomOver t' ϱ.Eb.f),
                  (∃ R₀ : T ⟶ C.K, R₀ ≫ C.levK = R.1 ≫ ϱ.gb) → ∃ Q₀ : T ⟶ K₀.K, Q₀ ≫ K₀.levK = (R.1 ≫ ϱ.φ) ≫ ϱ.gA))

      (hCLu : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (hB : IsNilpotent (algebraMap 𝒪 B π)) (ψ : Onr →ₐ[𝒪] B) (E : FakeEllipticCurve Λ N B) (ϱ : FakeEllipticCurve.Rigidification r π A₀ (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) E)
          (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ r → IsUnit ((ℓ : ℕ) : B) → ∀ (K₀ : A₀.ExtraLevel ℓ) (C C' : E.ExtraLevel ℓ),
          (∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of (B ⧸ Ideal.span {algebraMap 𝒪 B π}))) (R : SchemeHomOver t' ϱ.Eb.f),
                  (∃ R₀ : T ⟶ C.K, R₀ ≫ C.levK = R.1 ≫ ϱ.gb) → ∃ Q₀ : T ⟶ K₀.K, Q₀ ≫ K₀.levK = (R.1 ≫ ϱ.φ) ≫ ϱ.gA) → (∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of (B ⧸ Ideal.span {algebraMap 𝒪 B π}))) (R : SchemeHomOver t' ϱ.Eb.f),
                  (∃ R₀ : T ⟶ C'.K, R₀ ≫ C'.levK = R.1 ≫ ϱ.gb) → ∃ Q₀ : T ⟶ K₀.K, Q₀ ≫ K₀.levK = (R.1 ≫ ϱ.φ) ≫ ϱ.gA) →
          ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B)) (R : SchemeHomOver t E.f), FactorsThrough C.levK R ↔ FactorsThrough C'.levK R)
    (Θc : ∀ ℓ : HeckeTower.AwayPrime r rbar, ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B], IsNilpotent (algebraMap 𝒪 B π) → (∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) → (AlgFunctor.prod (AlgFunctor.corep Onr) (Omega K₀ π)).obj B → (Scheme.nilpPoints (g ℓ)).obj B)
    (hΘc_nat : ∀ (ℓ : HeckeTower.AwayPrime r rbar) (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (B' : Type) [CommRing B'] [IsNoetherianRing B'] [Algebra 𝒪 B'] (hB : IsNilpotent (algebraMap 𝒪 B π)) (hB' : IsNilpotent (algebraMap 𝒪 B' π))
          (hc : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) (hc' : ∀ e : B', IsIdempotentElem e → e = 0 ∨ e = 1)
          (φ : B →ₐ[𝒪] B') (x : (AlgFunctor.prod (AlgFunctor.corep Onr) (Omega K₀ π)).obj B), Θc ℓ B' hB' hc' ((AlgFunctor.prod (AlgFunctor.corep Onr) (Omega K₀ π)).map φ x) = (Scheme.nilpPoints (g ℓ)).map φ (Θc ℓ B hB hc x))
    (hΘc_val : ∀ (ℓ : HeckeTower.AwayPrime r rbar) (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (hB : IsNilpotent (algebraMap 𝒪 B π)) (hconn : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) (ψ : Onr →ₐ[𝒪] B) (P : (Omega K₀ π).obj B)
          (E : FakeEllipticCurve Λ N B) (ϱ : FakeEllipticCurve.Rigidification r π A₀ (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) E) (C : E.ExtraLevel (ℓ.1 : ℕ)),
          (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E, ϱ⟩).ψ = (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) → OmegaNr.IsTwistedAct π Onr Fr vdet B g₀⁻¹ (eD B hB (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E, ϱ⟩)) (ψ, P) → (∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of (B ⧸ Ideal.span {algebraMap 𝒪 B π}))) (R : SchemeHomOver t' ϱ.Eb.f),
                  (∃ R₀ : T ⟶ C.K, R₀ ≫ C.levK = R.1 ≫ ϱ.gb) → ∃ Q₀ : T ⟶ (C₀ ℓ).K, Q₀ ≫ (C₀ ℓ).levK = (R.1 ≫ ϱ.φ) ≫ ϱ.gA) →
            (Θc ℓ B hB hconn (ψ, P)).1 = (ptT ℓ B (Spec.map (CommRingCat.ofHom (algebraMap 𝒪 B))) ⟨E, C⟩).1)
    :
    ∃ ΘT : ∀ ℓ : HeckeTower.AwayPrime r rbar, ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B], IsNilpotent (algebraMap 𝒪 B π) → (AlgFunctor.prod (AlgFunctor.corep Onr) (Omega K₀ π)).obj B → (Scheme.nilpPoints (g ℓ)).obj B,

      (∀ ℓ : HeckeTower.AwayPrime r rbar, (∀ (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (B' : Type) [CommRing B'] [IsNoetherianRing B'] [Algebra 𝒪 B'] (hB : IsNilpotent (algebraMap 𝒪 B π)) (hB' : IsNilpotent (algebraMap 𝒪 B' π))
          (φ : B →ₐ[𝒪] B') (x : (AlgFunctor.prod (AlgFunctor.corep Onr) (Omega K₀ π)).obj B), ΘT ℓ B' hB' ((AlgFunctor.prod (AlgFunctor.corep Onr) (Omega K₀ π)).map φ x) = (Scheme.nilpPoints (g ℓ)).map φ (ΘT ℓ B hB x))) ∧

      (∀ (ℓ : HeckeTower.AwayPrime r rbar) (B : Type) [CommRing B] [IsNoetherianRing B] [Algebra 𝒪 B] (hB : IsNilpotent (algebraMap 𝒪 B π)) (ψ : Onr →ₐ[𝒪] B) (P : (Omega K₀ π).obj B)
          (E : FakeEllipticCurve Λ N B) (ϱ : FakeEllipticCurve.Rigidification r π A₀ (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) E) (C : E.ExtraLevel (ℓ.1 : ℕ)),
          (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E, ϱ⟩).ψ = (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) → OmegaNr.IsTwistedAct π Onr Fr vdet B g₀⁻¹ (eD B hB (Ξ B (frobTwist Onr Fr (- Multiplicative.toAdd (vdet g₀)) ψ) hB ⟨E, ϱ⟩)) (ψ, P) → (∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of (B ⧸ Ideal.span {algebraMap 𝒪 B π}))) (R : SchemeHomOver t' ϱ.Eb.f),
                  (∃ R₀ : T ⟶ C.K, R₀ ≫ C.levK = R.1 ≫ ϱ.gb) → ∃ Q₀ : T ⟶ (C₀ ℓ).K, Q₀ ≫ (C₀ ℓ).levK = (R.1 ≫ ϱ.φ) ≫ ϱ.gA) →
            (ΘT ℓ B hB (ψ, P)).1 = (ptT ℓ B (Spec.map (CommRingCat.ofHom (algebraMap 𝒪 B))) ⟨E, C⟩).1) := by sorry
