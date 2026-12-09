-- Prove2me | Theorems.hex_d5.hex_25.Thm_RamanujanPetersson_EtArithB3_exists_pullPt_iStar_isFrobPt_pull_FV_iso
-- name    : RamanujanPetersson.EtArithB3.exists_pullPt_iStar_isFrobPt_pull_FV_iso
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:10:55.704583+00:00
-- url     : https://prove2.me/theorems/d525fdee-4d87-5dc7-b332-225fa397f6bb
-- title:
--   Arithmetic monodromy along a closed curve $\operatorname{Spec} A/P \subset \operatorname{Spec} A$: the map $i_*$ on $\pi_1$, Frobenius elements, and pull-back of the lisse sheaf $F_V$
-- statement:
--   For an integrally closed noetherian domain $R$ with fraction field $F$ and a fixed algebraic closure $\bar F$, call a finite Galois subextension $F'/F$ of $\bar F$ unramified over $R$ if every inertia group of $\operatorname{Gal}(F'/F)$ at a prime of the integral closure of $R$ in $F'$ is trivial; let $F_U \subseteq \bar F$ be the compositum of all of them, $\pi_1(R) = \operatorname{Gal}(F_U/F)$ with its Krull topology (the étale fundamental group of $\operatorname{Spec} R$ at the generic point), and $O_R$ the integral closure of $R$ in $F_U$, on which $\pi_1(R)$ acts. For a field $\Omega$ with a ring endomorphism $\mathrm{Fr}$ and a ring map $u\colon R \to \Omega$, an element $\Phi \in \pi_1(R)$ is a Frobenius for $(\mathrm{Fr}, u)$ if some ring map $\tilde u\colon O_R \to \Omega$ extending $u$ satisfies $\tilde u(\Phi b) = \mathrm{Fr}(\tilde u(b))$ for all $b \in O_R$. For a finite Galois subextension $F'/F$ unramified over $R$, with $Y'$ the spectrum of the integral closure of $R$ in $F'$, a commutative ring $\Lambda$ and a representation $\rho$ of $\operatorname{Gal}(F'/F)$ on a $\Lambda$-module $V$, $F_V(\rho)$ denotes the étale sheaf of $\Lambda$-modules on $\operatorname{Spec} R$ whose sections over an étale $U \to \operatorname{Spec} R$ are the sections $s$ of the constant sheaf $V$ on $U \times_{\operatorname{Spec} R} Y'$ with $(1 \times \sigma)^* s = \rho(\sigma^{-1})\, s$ for all $\sigma \in \operatorname{Gal}(F'/F)$ (the lisse sheaf attached to $\rho$); its monodromy representation is $\rho \circ \operatorname{res}\colon \pi_1(R) \to \operatorname{Gal}(F'/F) \to \operatorname{GL}(V)$.
--
--   Let $A$ and $B$ be integrally closed noetherian domains with fraction fields $K$ and $L$, and $A \to B$ a surjective ring map whose kernel $P$ is a prime ideal with $A_P$ a discrete valuation ring (so $i\colon \operatorname{Spec} B \to \operatorname{Spec} A$ is the closed immersion of a normal integral subscheme of codimension one, e.g. a smooth curve in the affine plane). Then there exist a ring map $w\colon O_A \to O_B$ extending $A \to B$ and a group homomorphism $i_*\colon \pi_1(B) \to \pi_1(A)$ such that
--
--   1. $w(i_*(\sigma)\, b) = \sigma\, w(b)$ for all $\sigma \in \pi_1(B)$ and $b \in O_A$ (so $i_*$ maps into the decomposition group of $\ker w$; this property determines $i_*$);
--   2. $i_*$ is continuous;
--   3. $i_*$ sends Frobenius elements to Frobenius elements: if $\Phi \in \pi_1(B)$ is a Frobenius for $(\mathrm{Fr}, u)$ with $u\colon B \to \Omega$, then $i_*(\Phi) \in \pi_1(A)$ is a Frobenius for $(\mathrm{Fr}, u \circ (A \to B))$;
--   4. for every finite Galois subextension $L_1/K$ unramified over $A$, every commutative ring $\Lambda$ and every representation $\rho$ of $\operatorname{Gal}(L_1/K)$ on a finitely generated $\Lambda$-module $V$, there are a finite Galois subextension $L_2/L$ unramified over $B$ and a representation $\rho_2$ of $\operatorname{Gal}(L_2/L)$ on $V$ such that $\rho_2 \circ \operatorname{res} = (\rho \circ \operatorname{res}) \circ i_*$ on $\pi_1(B)$ and $i^* F_V(\rho) \cong F_V(\rho_2)$ as étale sheaves of $\Lambda$-modules on $\operatorname{Spec} B$.
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_EtArithB3_007`, whose import closure is a library of Galois covers, étale fundamental groups and étale sheaf theory on schemes built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects in the statement are: `unramSet A K` = the finite Galois subextensions `L` of `AlgebraicClosure K` unramified over `A` (`FiniteDimensional K L ∧ IsGalois K L ∧` every `Q.inertia (L ≃ₐ[K] L)` of a prime `Q` of `integralClosure A L` is `⊥`); `maxUnram A K` = their supremum $K_U$; `Pi1 A K = maxUnram A K ≃ₐ[K] maxUnram A K` (Krull topology); `proChart A K A = integralClosure A (maxUnram A K)` = $O_A$ with the Galois action; `IsFrobPt A K Fr u F` = `∃ w : proChart A K A →+* Ω, w.comp (algebraMap A (proChart A K A)) = u ∧ ∀ b, w (F • b) = Fr (w b)`; `coverOf A K L1 hL1` = the Galois cover of `Spec A` with ring `integralClosure A L1` and group `(coverOf A K L1 hL1).G = L1 ≃ₐ[K] L1` (its `Group` instance `GalCover.grp` is made a local instance); `FV C Λ ρ : EtSh Λ (Spec A)` = the sheaf $F_V(\rho)$ above, where `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `piRep L1 hL1 Λ ρ = ρ.comp (resL A K L1 hL1)` = its monodromy representation of `Pi1 A K`; `pull f Λ` = the pull-back functor of étale sheaves of $\Lambda$-modules along a morphism of schemes `f`, here `i = Spec.map (CommRingCat.ofHom (algebraMap A B))`. The statement is not vacuous: e.g. for a field $k$, $A = k[X, Y]$, $P = (Y)$ and $B = k[X]$ with $A \to B$ given by $Y \mapsto 0$, all hypotheses hold ($P$ is a height-one prime of the factorial ring $A$, so $A_P$ is a discrete valuation ring).
-- source:
--   SGA 1, Exposé V (decomposition and inertia groups, functoriality of the fundamental group) and Exposé X; P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1 (Frobenius elements); lemma B3 (arithmetic monodromy along closed immersions) of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_d8.hex_96.Def_RPLib_FX_EtArithB3_007
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open RamanujanPetersson RamanujanPetersson.GalCover RamanujanPetersson.CurveCoh RamanujanPetersson.Lefschetz
  RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] RamanujanPetersson.GalCover.grp

theorem RamanujanPetersson.EtArithB3.exists_pullPt_iStar_isFrobPt_pull_FV_iso
    {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    [IsIntegrallyClosed A] [IsNoetherianRing A] [CommRing B] [IsDomain B] [Field L] [Algebra B L]
    [IsFractionRing B L] [IsIntegrallyClosed B] [IsNoetherianRing B] [Algebra A B]
    (hs : Function.Surjective (algebraMap A B)) (P : Ideal A) [P.IsPrime]
    (hP : ∀ a, a ∈ P ↔ algebraMap A B a = 0) [IsDiscreteValuationRing (Localization.AtPrime P)] :
    ∃ (w : proChart A K A →+* proChart B L B) (i : Pi1 B L →* Pi1 A K),
      (∀ a : A, w (algebraMap A (proChart A K A) a) = algebraMap B (proChart B L B) (algebraMap A B a)) ∧
      (∀ (σ : Pi1 B L) (b : proChart A K A), w (i σ • b) = σ • w b) ∧
      Continuous i ∧
      (∀ (Ω : Type) [Field Ω] (Fr : Ω →+* Ω) (u : B →+* Ω) (F : Pi1 B L),
        IsFrobPt B L Fr u F → IsFrobPt A K Fr (u.comp (algebraMap A B)) (i F)) ∧
      ∀ (L1 : IntermediateField K (AlgebraicClosure K)) (hL1 : L1 ∈ unramSet A K)
        (Λ : Type) [CommRing Λ] (V : Type) [AddCommGroup V] [Module Λ V] [Module.Finite Λ V]
        (ρ : Representation Λ (coverOf A K L1 hL1).G V),
        ∃ (L2 : IntermediateField L (AlgebraicClosure L)) (hL2 : L2 ∈ unramSet B L)
          (ρ2 : Representation Λ (coverOf B L L2 hL2).G V),
          (∀ g : Pi1 B L, piRep L2 hL2 Λ ρ2 g = piRep L1 hL1 Λ ρ (i g)) ∧
          Nonempty ((pull (Spec.map (CommRingCat.ofHom (algebraMap A B))) Λ).obj
            (FV (coverOf A K L1 hL1) Λ ρ) ≅ FV (coverOf B L L2 hL2) Λ ρ2) := by
  sorry
