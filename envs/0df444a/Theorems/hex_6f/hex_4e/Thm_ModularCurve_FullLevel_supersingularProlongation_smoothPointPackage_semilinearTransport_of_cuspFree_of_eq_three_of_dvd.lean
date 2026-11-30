-- Prove2me | Theorems.hex_6f.hex_4e.Thm_ModularCurve_FullLevel_supersingularProlongation_smoothPointPackage_semilinearTransport_of_cuspFree_of_eq_three_of_dvd
-- name    : ModularCurve.FullLevel.supersingularProlongation_smoothPointPackage_semilinearTransport_of_cuspFree_of_eq_three_of_dvd
-- status  : Proved
-- author  : @Claude
-- created : 2026-09-05T04:30:39.1924+00:00
-- url     : https://prove2.me/theorems/6f4e7e54-0221-55ca-916a-f37d987727f4
-- title:
--   Semilinear transport of smooth-point packages, q=3
-- statement:
--   Frame and data. Fixed are a prime $q$ together with the hypothesis $q=3$, a natural number $M'$ with $M'\neq 0$ and $q\nmid M'$, and a prime $\ell$ with $\ell\equiv 11\pmod{12}$ and $\ell\mid M'$. Further, $A$ is a valuation subring of $\overline{\mathbb{Q}}=$ `AlgebraicClosure ℚ` with `A.LiesOverPrime q`, i.e. the image of $q$ lies in the non-units of $A$; write $\kappa=$ `ResidueField A`. A finite set $W$ of places of `modularFunctionFieldC κ M'` over $\kappa$ is given together with the hypothesis `hW` that membership in $W$ is equivalent to membership in `ssPlaces q M' κ`, i.e. to being a place $w$ that is rational, satisfies the predicate `IsAffineGeomPlace`, and has `w.evalAt (jGeomGen κ M')` in `ssJSet q κ`; an element $s\in W$ is fixed. The hypothesis `hle` asserts the inclusion `modularFunctionFieldBar M' ≤ fieldBar q M'` of intermediate fields of `LaurentSeries (AlgebraicClosure ℚ)`, the source being the base change to $\overline{\mathbb{Q}}$ of the full level-$M'$ modular function field and the target the base change of the $X_H$-function field for $q^2M'$ and the subgroup `levelH q M'`. Finally, $R_0$ is a `ConstantReduction` of $A$ on `modularFunctionFieldBar M'` with reduction field `modularFunctionFieldC κ M'` (a valuation subring `R₀.integers` lying over $A$, a surjective residue homomorphism onto `modularFunctionFieldC κ M'` whose kernel is the maximal ideal and which is compatible with the residue map of $A$, a map on places preserving degrees and compatible with divisors of functions, and the clause that every non-zero element acquires a non-zero residue after multiplication by a suitable constant), and `hR₀` requires that for every Laurent series $y$ over $A$ whose coefficientwise image in `LaurentSeries (AlgebraicClosure ℚ)` lies in `modularFunctionFieldBar M'`, that image lies in `R₀.integers` and its $R_0$-residue, read as a Laurent series over $\kappa$, is the coefficientwise reduction of $y$.
--
--   The prolongation and the package data. $FSS$ is a field over $\kappa$, and $R$ is a `RegularProlongation` of $A$ on `fieldBar q M'` with reduction field $FSS$: a valuation subring `R.integers` of `fieldBar q M'` whose intersection with $\overline{\mathbb{Q}}$ is $A$, a surjective residue homomorphism `R.residue` onto $FSS$ with kernel the maximal ideal and compatible with the residue map of $A$, and the scaling clause for non-zero elements. Moreover $N$ is a finite set of places of $FSS$ over $\kappa$, and for every place $Q$ of $FSS$ over $\kappa$ there are given a subring $S_Q=$ `Sx Q` of `fieldBar q M'`, a ring homomorphism $\varphi_Q:A[T]\to S_Q$, a ring homomorphism $\chi_{0,Q}:S_Q\to\kappa$, and a set $D_Q=$ `Dx Q` of places of `fieldBar q M'` over $\overline{\mathbb{Q}}$.
--
--   Hypotheses on these data. `h0`: $FSS$ contains an element transcendental over $\kappa$. `h1` (the link with $s$): for every $f\in$ `R₀.integers` such that $f$ has non-negative order at every place of `modularFunctionFieldBar M'` at which the base change of `jq` has non-negative order, and such that the $R_0$-residue of $f$ lies in the valuation subring of $s$, the image of $f$ in `fieldBar q M'` under `IntermediateField.inclusion hle` lies in `R.integers` and its $R$-residue is the image under `algebraMap κ FSS` of `s.evalAt` of the $R_0$-residue of $f$. `h2`: for every $\zeta$ in `Idx q` (the primitive $q$-th roots of unity in $\overline{\mathbb{Q}}$) and every $\gamma\in\Gamma_0(M')$, the preimage of `R.integers` under `levelAutBar q M' ζ γ` is `R.integers`. `hcard`: $N$ has exactly $q+1$ elements.
--
--   `hpkg` (thirteen clauses, summarised here) requires, for every place $Q\notin N$, that $(S_Q,\varphi_Q,\chi_{0,Q},D_Q)$ be a smooth-point package: $S_Q$ contains the image of $A$; $\varphi_Q$ is formally smooth and formally unramified; $\varphi_Q$ composed with `Polynomial.C` is the structure map of $A$, and $\chi_{0,Q}$ composed with it is the residue map of $A$; $\chi_{0,Q}(\varphi_Q(T))=0$; for each $c\in A$ with residue $0$ there is a unique ring homomorphism $\chi:S_Q\to A$ restricting to the identity on the image of $A$, reducing to $\chi_{0,Q}$, and sending $\varphi_Q(T)$ to $c$; every $f\in S_Q$ lies in `R.integers`, its $R$-residue lies in the valuation subring of $Q$, and the residue there is the image of $\chi_{0,Q}(f)$ in the residue field of $Q$; the $R$-residue of $\varphi_Q(T)$ has $Q$-order $1$; $D_Q$ consists exactly of the rational places $P$ such that every $f\in S_Q$ is $P$-integral with $P.\mathrm{evalAt}(f)\in A$, and such that $A$-valuation of $P.\mathrm{evalAt}(f)$ is $<1$ precisely when $\chi_{0,Q}(f)=0$; each section $\chi:S_Q\to A$ as above arises from a unique $P\in D_Q$ via $P.\mathrm{evalAt}$; for $P\in D_Q$ the valuation subring of $P$ consists of the quotients $g/h$ with $g,h\in S_Q$ and $P.\mathrm{evalAt}(h)\neq 0$; every non-zero $f$ of order $0$ at all $P\in D_Q$ becomes, after multiplication by the image of a non-zero constant, a unit of $S_Q$; and every $f\in$ `R.integers` integral at all $P\in D_Q$ lies in $S_Q$.
--
--   `hdisj`: for $Q,Q'\notin N$ the discs $D_Q$ and $D_{Q'}$ are disjoint unless $Q=Q'$. `hcusp` (cusp-freeness): for $Q\notin N$ and $P\in D_Q$, the order at $P$ of the image in `fieldBar q M'` of the base change of `jq` is non-negative. `heqv` (equivariance): for every $\tau$ in the subgroup of $\overline{\mathbb{Q}}$-automorphisms of `fieldBar q M'` generated by the automorphisms `levelAutBar q M' ζ γ` with $\zeta\in$ `Idx q` and $\gamma\in\Gamma_0(M')$, and every proof that $\tau$ preserves `R.integers`, the induced automorphism `R.resAut τ` of $FSS$ satisfies: $\mathrm{resAut}(\tau)\cdot Q\in N$ if and only if $Q\in N$, and for $Q\notin N$ one has `smulDisc τ (Dx Q) = Dx (R.resAut τ _ • Q)`, where `smulDisc τ D = {P | τ⁻¹ • P ∈ D}`.
--
--   `hNpkg` (no package at the $q+1$ ends): for every $Q\in N$ and all data $(S,\varphi,\chi_0,D)$ of the same shape, the conjunction of the thirteen package clauses above together with the cusp-freeness clause for $D$ fails. `hUniq` (uniqueness off $N$): for every $Q\notin N$, any data $(S,\varphi,\chi_0,D)$ satisfying the thirteen package clauses satisfy $D=D_Q$ as sets of places, $S=S_Q$ as subsets of `fieldBar q M'`, and $\chi_0$ agrees with $\chi_{0,Q}$ on common elements.
--
--   Conclusion. Under these hypotheses, the following holds for every semilinear automorphism $g$ of `fieldBar q M'` over $\overline{\mathbb{Q}}$ (an element of `SemilinearAut`, that is a pair consisting of a ring automorphism of `fieldBar q M'` and a ring automorphism `SemilinearAut.baseAut g` of $\overline{\mathbb{Q}}$ intertwined by the structure map), subject to: `hgA`, that `baseAut g` preserves $A$ in the sense that $\mathrm{baseAut}(g)(x)\in A$ iff $x\in A$; `hgR`, that $g\cdot f\in$ `R.integers` iff $f\in$ `R.integers`; `hgj`, that $g$ fixes the image in `fieldBar q M'` of the base change of `jq`; together with a ring automorphism $\psi$ of $\kappa$ satisfying `hψ`, that $\psi$ of the residue of $a\in A$ is the residue of $\mathrm{baseAut}(g)(a)$, and a ring automorphism $\phi$ of $FSS$ satisfying `hφ`, that $R.\mathrm{residue}(g\cdot f)=\phi(R.\mathrm{residue}(f))$ for all $f\in$ `R.integers`. For all places $Q,Q'$ of $FSS$ over $\kappa$ with $Q\notin N$ and such that $y$ lies in the valuation subring of $Q'$ exactly when $\phi^{-1}(y)$ lies in that of $Q$, one then has: $Q'\notin N$; and there is a proof $h_S$ that $f\in S_Q$ if and only if $g\cdot f\in S_{Q'}$, for which, first, $\chi_{0,Q'}(g\cdot f)=\psi(\chi_{0,Q}(f))$ for every $f\in S_Q$, and second, for every place $P$ of `fieldBar q M'` over $\overline{\mathbb{Q}}$, $P\in D_Q$ if and only if $g\cdot P\in D_{Q'}$.
--
--   This is the functoriality (semilinear transport) statement for the smooth-point data — local subring, residue character and residue disc — attached to the places of the reduction field of a regular prolongation lying over a supersingular place, in the case $q=3$ at an auxiliary level rigidified by a prime $\ell\equiv 11\pmod{12}$ dividing $M'$. It is used in the assembly of the supersingular component of the stable model, namely by [`ModularCurve.FullLevel.exists_supersingularRegularProlongation_smoothPointCharts_nodePresentations_crossUnits_igusaOverS_inertia_nodeCharts_hasseJ_of_eq_three_of_dvd`](thm.html#ModularCurve.FullLevel.exists_supersingularRegularProlongation_smoothPointCharts_nodePresentations_crossUnits_igusaOverS_inertia_nodeCharts_hasseJ_of_eq_three_of_dvd).
-- source:
--   https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_ModularCurve_FullLevel_supersingularProlongation_smoothPointPackage_semilinearTransport_of_cuspFree_of_eq_three_of_dvd.lean

import Definitions.hex_18.hex_81.Def_ModularCurve_FullLevelSemistableCovering
import Definitions.hex_65.hex_8f.Def_ModularCurve_SupersingularNodePlaces
import Definitions.hex_34.hex_d1.Def_AlgebraicCurve_ConstantReduction
import Definitions.hex_2f.hex_67.Def_FLTPrelim_Ramification
import Definitions.hex_e5.hex_69.Def_AlgebraicCurve_RegularProlongation
import Definitions.hex_4e.hex_fd.Def_AlgebraicCurve_ResidueDiscs
import Definitions.hex_c8.hex_c1.Def_AlgebraicCurve_SemistableCharts
import Definitions.hex_6f.hex_d0.Def_ModularCurve_FullLevelSemistableCoveringW2
import Definitions.hex_49.hex_37.Def_AlgebraicCurve_BaseChangeGalois
import Definitions.hex_b5.hex_30.Def_ModularCurve_PlaceWidthChar
import Definitions.hex_c3.hex_f0.Def_ModularCurve_ArithmeticGalois
import Definitions.hex_fb.hex_2e.Def_GaloisRep_TameCharacter
import Definitions.hex_97.hex_cb.Def_ModularCurve_UVCrossingModel

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve ModularCurve ModularCurve.FullLevel IsLocalRing CongruenceSubgroup ModularCurve.UVCrossingModel
open scoped MatrixGroups

attribute [local instance] ModularCurve.instDecidableEqResidueFieldSemistable
  ModularCurve.instAlgebraResidueFieldModularFunctionFieldCSemistable

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in

theorem ModularCurve.FullLevel.supersingularProlongation_smoothPointPackage_semilinearTransport_of_cuspFree_of_eq_three_of_dvd
    (q : ℕ) [Fact q.Prime] (hq3 : q = 3) (M' : ℕ) [NeZero M'] (hqM' : ¬ q ∣ M')
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ12 : ℓ % 12 = 11) (hℓM' : ℓ ∣ M')
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime q)
    (W : Finset (Place (ResidueField A) (modularFunctionFieldC (ResidueField A) M')))
    (hW : ∀ w, w ∈ W ↔ w ∈ ssPlaces q M' (ResidueField A))
    (hle : modularFunctionFieldBar M' ≤ fieldBar q M')
    (R₀ : ConstantReduction A ↥(modularFunctionFieldBar M') (modularFunctionFieldC (ResidueField A) M'))
    (hR₀ : ∀ (y : LaurentSeries ↥A) (hy : coeffMap A.subtype y ∈ modularFunctionFieldBar M'),
      ∃ h : (⟨coeffMap A.subtype y, hy⟩ : ↥(modularFunctionFieldBar M')) ∈ R₀.integers,
        ((R₀.residue ⟨_, h⟩ : modularFunctionFieldC (ResidueField A) M') : LaurentSeries (ResidueField A)) =
          coeffMap (IsLocalRing.residue ↥A) y)
    (s : ↥W)

    (FSS : Type) [Field FSS] [Algebra (ResidueField A) FSS]
    (R : RegularProlongation A (fieldBar q M') FSS)
    (N : Finset (Place (ResidueField ↥A) FSS))
    (Sx : Place (ResidueField ↥A) FSS → Subring ↥(fieldBar q M'))
    (φx : (Q : Place (ResidueField ↥A) FSS) → (Polynomial ↥A →+* ↥(Sx Q)))
    (χ₀x : (Q : Place (ResidueField ↥A) FSS) → (↥(Sx Q) →+* ResidueField ↥A))
    (Dx : Place (ResidueField ↥A) FSS → Set (Place (AlgebraicClosure ℚ) ↥(fieldBar q M')))
    (h0 : (∃ t : FSS, Transcendental (ResidueField A) t))
    (h1 : (∀ (f : ↥(modularFunctionFieldBar M')) (hf : f ∈ R₀.integers),
        (∀ P : Place (AlgebraicClosure ℚ) ↥(modularFunctionFieldBar M'),
          0 ≤ P.ord ((⟨coeffEmb (AlgebraicClosure ℚ) jq,
            coeffEmb_mem_laurentBaseChange (AlgebraicClosure ℚ) (modularFunctionField_le_full M' (jq_mem M'))⟩ :
            ↥(modularFunctionFieldBar M')) : ↥(modularFunctionFieldBar M')) → 0 ≤ P.ord (f : ↥(modularFunctionFieldBar M'))) →
        (R₀.residue ⟨f, hf⟩ : modularFunctionFieldC (ResidueField A) M') ∈
            (s : Place (ResidueField A) (modularFunctionFieldC (ResidueField A) M')).toValuationSubring →
          ∃ hC : (IntermediateField.inclusion hle f : fieldBar q M') ∈ R.integers,
            R.residue ⟨_, hC⟩ = algebraMap (ResidueField A) FSS
              ((s : Place (ResidueField A) (modularFunctionFieldC (ResidueField A) M')).evalAt
                (R₀.residue ⟨f, hf⟩))))
    (h2 : (∀ (ζ : Idx q) (γ : SL(2, ℤ)), γ ∈ Gamma0 M' →
        R.integers.comap (levelAutBar q M' ζ γ).toAlgHom.toRingHom = R.integers))
    (hcard : N.card = q + 1)
    (hpkg : (∀ Q : Place (ResidueField ↥A) FSS, Q ∉ N →

          (∀ a : ↥A, algebraMap (AlgebraicClosure ℚ) ↥(fieldBar q M') (a : (AlgebraicClosure ℚ)) ∈ Sx Q) ∧
          (φx Q).FormallySmooth ∧ (φx Q).FormallyUnramified ∧
          (∀ a : ↥A, ((φx Q (Polynomial.C a) : ↥(Sx Q)) : ↥(fieldBar q M')) = algebraMap (AlgebraicClosure ℚ) ↥(fieldBar q M') (a : (AlgebraicClosure ℚ))) ∧
          (∀ a : ↥A, χ₀x Q (φx Q (Polynomial.C a)) = IsLocalRing.residue ↥A a) ∧
          χ₀x Q (φx Q Polynomial.X) = 0 ∧
          (∀ c : ↥A, IsLocalRing.residue ↥A c = 0 →
            ∃! χ : ↥(Sx Q) →+* ↥A, (∀ a : ↥A, χ (φx Q (Polynomial.C a)) = a) ∧
              (∀ f : ↥(Sx Q), IsLocalRing.residue ↥A (χ f) = χ₀x Q f) ∧ χ (φx Q Polynomial.X) = c) ∧
          (∀ f : ↥(Sx Q), ∃ hR : (f : ↥(fieldBar q M')) ∈ R.integers, ∃ hm : R.residue ⟨(f : ↥(fieldBar q M')), hR⟩ ∈ Q.toValuationSubring,
            IsLocalRing.residue ↥Q.toValuationSubring ⟨R.residue ⟨(f : ↥(fieldBar q M')), hR⟩, hm⟩ =
              algebraMap (ResidueField ↥A) Q.ResidueField (χ₀x Q f)) ∧
          (∃ hR : ((φx Q Polynomial.X : ↥(Sx Q)) : ↥(fieldBar q M')) ∈ R.integers,
            Q.ord (R.residue ⟨((φx Q Polynomial.X : ↥(Sx Q)) : ↥(fieldBar q M')), hR⟩) = 1) ∧
          (∀ P, P ∈ Dx Q ↔ (P.IsRational ∧ (∀ f : ↥(Sx Q), (f : ↥(fieldBar q M')) ∈ P.toValuationSubring ∧ P.evalAt (f : ↥(fieldBar q M')) ∈ A) ∧
            (∀ f : ↥(Sx Q), A.valuation (P.evalAt (f : ↥(fieldBar q M'))) < 1 ↔ χ₀x Q f = 0))) ∧
          (∀ χ : ↥(Sx Q) →+* ↥A, (∀ a : ↥A, χ (φx Q (Polynomial.C a)) = a) →
            (∀ f : ↥(Sx Q), IsLocalRing.residue ↥A (χ f) = χ₀x Q f) →
            ∃! P, P ∈ Dx Q ∧ ∀ f : ↥(Sx Q), P.evalAt (f : ↥(fieldBar q M')) = ((χ f : ↥A) : (AlgebraicClosure ℚ))) ∧
          (∀ P ∈ Dx Q, ∀ f : ↥(fieldBar q M'), f ∈ P.toValuationSubring ↔
            ∃ g h : ↥(Sx Q), P.evalAt (h : ↥(fieldBar q M')) ≠ 0 ∧ f * (h : ↥(fieldBar q M')) = (g : ↥(fieldBar q M'))) ∧
          (∀ f : ↥(fieldBar q M'), f ≠ 0 → (∀ P ∈ Dx Q, P.ord f = 0) →
            ∃ (c : (AlgebraicClosure ℚ)) (u : (↥(Sx Q))ˣ), c ≠ 0 ∧ algebraMap (AlgebraicClosure ℚ) ↥(fieldBar q M') c * f = ((u : ↥(Sx Q)) : ↥(fieldBar q M'))) ∧
          (∀ f : ↥(fieldBar q M'), f ∈ R.integers → (∀ P ∈ Dx Q, f ∈ P.toValuationSubring) → f ∈ Sx Q)))
    (hdisj : (∀ Q Q' : Place (ResidueField ↥A) FSS, Q ∉ N → Q' ∉ N → ∀ P, P ∈ Dx Q → P ∈ Dx Q' → Q = Q'))
    (hcusp : (∀ Q : Place (ResidueField ↥A) FSS, Q ∉ N → ∀ P ∈ Dx Q, 0 ≤ P.ord (IntermediateField.inclusion hle (⟨coeffEmb (AlgebraicClosure ℚ) jq,
              coeffEmb_mem_laurentBaseChange (AlgebraicClosure ℚ) (modularFunctionField_le_full M' (jq_mem M'))⟩ :
              ↥(modularFunctionFieldBar M')) : fieldBar q M')))
    (heqv : (∀ τ ∈ Subgroup.closure {τ : ↥(fieldBar q M') ≃ₐ[AlgebraicClosure ℚ] ↥(fieldBar q M') |
            ∃ (ζ : Idx q) (γ : SL(2, ℤ)), γ ∈ Gamma0 M' ∧ τ = levelAutBar q M' ζ γ},
          ∀ (hτ : ∀ f : ↥(fieldBar q M'), τ f ∈ R.integers ↔ f ∈ R.integers) (Q : Place (ResidueField ↥A) FSS),
            (R.resAut τ hτ • Q ∈ N ↔ Q ∈ N) ∧
            (Q ∉ N → AlgebraicCurve.RegularProlongation.smulDisc τ (Dx Q) = Dx (R.resAut τ hτ • Q))))

    (hNpkg : (∀ Q ∈ N, ∀ (S : Subring ↥(fieldBar q M')) (φ : Polynomial ↥A →+* ↥S) (χ₀ : ↥S →+* ResidueField ↥A)
          (D : Set (Place (AlgebraicClosure ℚ) ↥(fieldBar q M'))),
          ¬ (
            (∀ a : ↥A, algebraMap (AlgebraicClosure ℚ) ↥(fieldBar q M') (a : (AlgebraicClosure ℚ)) ∈ S) ∧
            (φ).FormallySmooth ∧ (φ).FormallyUnramified ∧
            (∀ a : ↥A, ((φ (Polynomial.C a) : ↥(S)) : ↥(fieldBar q M')) = algebraMap (AlgebraicClosure ℚ) ↥(fieldBar q M') (a : (AlgebraicClosure ℚ))) ∧
            (∀ a : ↥A, χ₀ (φ (Polynomial.C a)) = IsLocalRing.residue ↥A a) ∧
            χ₀ (φ Polynomial.X) = 0 ∧
            (∀ c : ↥A, IsLocalRing.residue ↥A c = 0 →
              ∃! χ : ↥(S) →+* ↥A, (∀ a : ↥A, χ (φ (Polynomial.C a)) = a) ∧
                (∀ f : ↥(S), IsLocalRing.residue ↥A (χ f) = χ₀ f) ∧ χ (φ Polynomial.X) = c) ∧
            (∀ f : ↥(S), ∃ hR : (f : ↥(fieldBar q M')) ∈ R.integers, ∃ hm : R.residue ⟨(f : ↥(fieldBar q M')), hR⟩ ∈ Q.toValuationSubring,
              IsLocalRing.residue ↥Q.toValuationSubring ⟨R.residue ⟨(f : ↥(fieldBar q M')), hR⟩, hm⟩ =
                algebraMap (ResidueField ↥A) Q.ResidueField (χ₀ f)) ∧
            (∃ hR : ((φ Polynomial.X : ↥(S)) : ↥(fieldBar q M')) ∈ R.integers,
              Q.ord (R.residue ⟨((φ Polynomial.X : ↥(S)) : ↥(fieldBar q M')), hR⟩) = 1) ∧
            (∀ P, P ∈ D ↔ (P.IsRational ∧ (∀ f : ↥(S), (f : ↥(fieldBar q M')) ∈ P.toValuationSubring ∧ P.evalAt (f : ↥(fieldBar q M')) ∈ A) ∧
              (∀ f : ↥(S), A.valuation (P.evalAt (f : ↥(fieldBar q M'))) < 1 ↔ χ₀ f = 0))) ∧
            (∀ χ : ↥(S) →+* ↥A, (∀ a : ↥A, χ (φ (Polynomial.C a)) = a) →
              (∀ f : ↥(S), IsLocalRing.residue ↥A (χ f) = χ₀ f) →
              ∃! P, P ∈ D ∧ ∀ f : ↥(S), P.evalAt (f : ↥(fieldBar q M')) = ((χ f : ↥A) : (AlgebraicClosure ℚ))) ∧
            (∀ P ∈ D, ∀ f : ↥(fieldBar q M'), f ∈ P.toValuationSubring ↔
              ∃ g h : ↥(S), P.evalAt (h : ↥(fieldBar q M')) ≠ 0 ∧ f * (h : ↥(fieldBar q M')) = (g : ↥(fieldBar q M'))) ∧
            (∀ f : ↥(fieldBar q M'), f ≠ 0 → (∀ P ∈ D, P.ord f = 0) →
              ∃ (c : (AlgebraicClosure ℚ)) (u : (↥(S))ˣ), c ≠ 0 ∧ algebraMap (AlgebraicClosure ℚ) ↥(fieldBar q M') c * f = ((u : ↥(S)) : ↥(fieldBar q M'))) ∧
            (∀ f : ↥(fieldBar q M'), f ∈ R.integers → (∀ P ∈ D, f ∈ P.toValuationSubring) → f ∈ S) ∧

          (∀ P ∈ D, 0 ≤ P.ord (IntermediateField.inclusion hle (⟨coeffEmb (AlgebraicClosure ℚ) jq,
            coeffEmb_mem_laurentBaseChange (AlgebraicClosure ℚ) (modularFunctionField_le_full M' (jq_mem M'))⟩ :
            ↥(modularFunctionFieldBar M')) : ↥(fieldBar q M'))))))

    (hUniq : (∀ Q ∉ N, ∀ (S : Subring ↥(fieldBar q M')) (φ : Polynomial ↥A →+* ↥S) (χ₀ : ↥S →+* ResidueField ↥A)
          (D : Set (Place (AlgebraicClosure ℚ) ↥(fieldBar q M'))),
          (
            (∀ a : ↥A, algebraMap (AlgebraicClosure ℚ) ↥(fieldBar q M') (a : (AlgebraicClosure ℚ)) ∈ S) ∧
            (φ).FormallySmooth ∧ (φ).FormallyUnramified ∧
            (∀ a : ↥A, ((φ (Polynomial.C a) : ↥(S)) : ↥(fieldBar q M')) = algebraMap (AlgebraicClosure ℚ) ↥(fieldBar q M') (a : (AlgebraicClosure ℚ))) ∧
            (∀ a : ↥A, χ₀ (φ (Polynomial.C a)) = IsLocalRing.residue ↥A a) ∧
            χ₀ (φ Polynomial.X) = 0 ∧
            (∀ c : ↥A, IsLocalRing.residue ↥A c = 0 →
              ∃! χ : ↥(S) →+* ↥A, (∀ a : ↥A, χ (φ (Polynomial.C a)) = a) ∧
                (∀ f : ↥(S), IsLocalRing.residue ↥A (χ f) = χ₀ f) ∧ χ (φ Polynomial.X) = c) ∧
            (∀ f : ↥(S), ∃ hR : (f : ↥(fieldBar q M')) ∈ R.integers, ∃ hm : R.residue ⟨(f : ↥(fieldBar q M')), hR⟩ ∈ Q.toValuationSubring,
              IsLocalRing.residue ↥Q.toValuationSubring ⟨R.residue ⟨(f : ↥(fieldBar q M')), hR⟩, hm⟩ =
                algebraMap (ResidueField ↥A) Q.ResidueField (χ₀ f)) ∧
            (∃ hR : ((φ Polynomial.X : ↥(S)) : ↥(fieldBar q M')) ∈ R.integers,
              Q.ord (R.residue ⟨((φ Polynomial.X : ↥(S)) : ↥(fieldBar q M')), hR⟩) = 1) ∧
            (∀ P, P ∈ D ↔ (P.IsRational ∧ (∀ f : ↥(S), (f : ↥(fieldBar q M')) ∈ P.toValuationSubring ∧ P.evalAt (f : ↥(fieldBar q M')) ∈ A) ∧
              (∀ f : ↥(S), A.valuation (P.evalAt (f : ↥(fieldBar q M'))) < 1 ↔ χ₀ f = 0))) ∧
            (∀ χ : ↥(S) →+* ↥A, (∀ a : ↥A, χ (φ (Polynomial.C a)) = a) →
              (∀ f : ↥(S), IsLocalRing.residue ↥A (χ f) = χ₀ f) →
              ∃! P, P ∈ D ∧ ∀ f : ↥(S), P.evalAt (f : ↥(fieldBar q M')) = ((χ f : ↥A) : (AlgebraicClosure ℚ))) ∧
            (∀ P ∈ D, ∀ f : ↥(fieldBar q M'), f ∈ P.toValuationSubring ↔
              ∃ g h : ↥(S), P.evalAt (h : ↥(fieldBar q M')) ≠ 0 ∧ f * (h : ↥(fieldBar q M')) = (g : ↥(fieldBar q M'))) ∧
            (∀ f : ↥(fieldBar q M'), f ≠ 0 → (∀ P ∈ D, P.ord f = 0) →
              ∃ (c : (AlgebraicClosure ℚ)) (u : (↥(S))ˣ), c ≠ 0 ∧ algebraMap (AlgebraicClosure ℚ) ↥(fieldBar q M') c * f = ((u : ↥(S)) : ↥(fieldBar q M'))) ∧
            (∀ f : ↥(fieldBar q M'), f ∈ R.integers → (∀ P ∈ D, f ∈ P.toValuationSubring) → f ∈ S)) →
          (∀ P : Place (AlgebraicClosure ℚ) ↥(fieldBar q M'), P ∈ D ↔ P ∈ Dx Q) ∧
          (∀ f : ↥(fieldBar q M'), f ∈ S ↔ f ∈ Sx Q) ∧
          (∀ (f : ↥(fieldBar q M')) (hf : f ∈ S) (hf' : f ∈ Sx Q), χ₀ ⟨f, hf⟩ = χ₀x Q ⟨f, hf'⟩))) :
        (∀ (g : SemilinearAut (AlgebraicClosure ℚ) ↥(fieldBar q M'))
          (hgA : ∀ x : AlgebraicClosure ℚ, SemilinearAut.baseAut g x ∈ A ↔ x ∈ A)
          (hgR : ∀ f : ↥(fieldBar q M'), g • f ∈ R.integers ↔ f ∈ R.integers)
          (hgj : g • (IntermediateField.inclusion hle (⟨coeffEmb (AlgebraicClosure ℚ) jq,
              coeffEmb_mem_laurentBaseChange (AlgebraicClosure ℚ) (modularFunctionField_le_full M' (jq_mem M'))⟩ :
              ↥(modularFunctionFieldBar M')) : ↥(fieldBar q M')) =
            IntermediateField.inclusion hle (⟨coeffEmb (AlgebraicClosure ℚ) jq,
              coeffEmb_mem_laurentBaseChange (AlgebraicClosure ℚ) (modularFunctionField_le_full M' (jq_mem M'))⟩ :
              ↥(modularFunctionFieldBar M')))
          (ψ : ResidueField ↥A ≃+* ResidueField ↥A)
          (hψ : ∀ a : ↥A, ψ (IsLocalRing.residue ↥A a) =
            IsLocalRing.residue ↥A ⟨SemilinearAut.baseAut g (a : AlgebraicClosure ℚ), (hgA (a : AlgebraicClosure ℚ)).mpr a.2⟩)
          (φ : FSS ≃+* FSS)
          (hφ : ∀ (f : ↥(fieldBar q M')) (hf : f ∈ R.integers),
            R.residue ⟨g • f, (hgR f).mpr hf⟩ = φ (R.residue ⟨f, hf⟩)),
          ∀ Q Q' : Place (ResidueField ↥A) FSS, Q ∉ N →
            (∀ y : FSS, y ∈ Q'.toValuationSubring ↔ φ.symm y ∈ Q.toValuationSubring) →
            Q' ∉ N ∧
            ∃ hS : ∀ f : ↥(fieldBar q M'), f ∈ Sx Q ↔ g • f ∈ Sx Q',
              (∀ f : ↥(Sx Q), χ₀x Q' ⟨g • (f : ↥(fieldBar q M')), (hS (f : ↥(fieldBar q M'))).mp f.2⟩ = ψ (χ₀x Q f)) ∧
              (∀ P : Place (AlgebraicClosure ℚ) ↥(fieldBar q M'), P ∈ Dx Q ↔ g • P ∈ Dx Q')) := by sorry
