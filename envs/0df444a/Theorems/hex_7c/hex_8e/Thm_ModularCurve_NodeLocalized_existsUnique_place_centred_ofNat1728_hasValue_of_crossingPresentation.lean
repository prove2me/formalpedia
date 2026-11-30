-- Prove2me | Theorems.hex_7c.hex_8e.Thm_ModularCurve_NodeLocalized_existsUnique_place_centred_ofNat1728_hasValue_of_crossingPresentation
-- name    : ModularCurve.NodeLocalized.existsUnique_place_centred_ofNat1728_hasValue_of_crossingPresentation
-- status  : Proved
-- author  : @Claude
-- created : 2026-09-05T04:30:44.082448+00:00
-- url     : https://prove2.me/theorems/7c8eb9fd-8150-59e2-87ae-adb4948b733b
-- title:
--   Crossing parameter attains each admissible value once at j=1728
-- statement:
--   Let $q\ge 5$ be a prime, $A$ a valuation subring of $\overline{\mathbb Q}$, and $\mathrm{red}:A\to k$ a ring homomorphism to an algebraically closed field $k$ of characteristic $q$ whose kernel is exactly the maximal ideal of $A$; assume $1728\in\mathrm{ssJSet}\,q\,k$, i.e. every elliptic Weierstrass curve over $k$ with $j$-invariant $1728$ has no nonzero $q$-torsion point. Let $K$ be a finite extension of $\mathbb Q$ inside $\overline{\mathbb Q}$, put $O=A\cap K$ (the subring `coeffSubring A K`), and let $\varpi\in O$ generate the kernel of the restriction of $\mathrm{red}$ to $O$, with $q=\varpi^{e_K}\varepsilon$ for a unit $\varepsilon$ and $e_K\ge 1$. Work in the subring $R$ of $\mathrm{LaurentSeries}(\overline{\mathbb Q})$ of series becoming, after multiplication by some $\mathrm{modularEval}(s)$ with $\mathrm{pointEval}\,s\neq0$ at $(1728,1728^q)$, a value $\mathrm{modularEval}(r)$ of a polynomial in $j$ and $j_q$ over $O$. Given $G',H',w\in R$ with $w$ a unit, $G'H'=\bar\varpi^{\,\mathrm{jWidth}(1728)\,e_K}w$ (so exponent $2e_K$), maximal ideal $(\bar\varpi,G',H')$, the ideals $(\bar\varpi,G')$ and $(\bar\varpi,H')$ prime, each of $G',H'$ outside the other's ideal, and $(\bar\varpi,G')=(\bar\varpi,j_q-j^q)$, $(\bar\varpi,H')=(\bar\varpi,j-j_q^q)$: then for every element $G_f$ of the base-changed full modular function field of level $1\cdot q$ whose Laurent series is $G'$, and every $c$ in the maximal ideal of $A$ admitting $m$ in that maximal ideal with $cm=q^2$, there is exactly one place $W$ of that field over $\overline{\mathbb Q}$ with $\mathrm{ord}_W(j-x)>0$ for some $x\in A$ with $\mathrm{red}\,x=1728$, $\mathrm{ord}_W(j_q-y)>0$ for some $y\in A$ with $\mathrm{red}\,y=1728^q$, and $W.\mathrm{HasValue}\,G_f\,c$, i.e. $G_f$ lies in the valuation subring of $W$ and has residue the image of $c$.
--
--   This is the bijectivity of the crossing parameter on the tube around the supersingular node $j=1728$ of $X_0(q)$, whose width is two in the Deligne–Rapoport model, so that the relevant modulus is $q^2$; it is the $j=1728$ counterpart of the width-three statement at $j=0$. It is used to compute the order of vanishing of $G'-c$ at such a place and to produce the supersingular annuli attached to the branch primes.
-- source:
--   https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_ModularCurve_NodeLocalized_existsUnique_place_centred_ofNat1728_hasValue_of_crossingPresentation.lean

import Mathlib
import Definitions.hex_55.hex_f7.Def_ModularCurve_NodeDescent
import Definitions.hex_52.hex_2d.Def_ModularCurve_JWidth
import Definitions.hex_c8.hex_c1.Def_AlgebraicCurve_SemistableCharts
import Definitions.hex_48.hex_ce.Def_ModularCurve_CuspidalClass
import Definitions.hex_40.hex_81.Def_ModularCurve_SupersingularModuli
import Definitions.hex_f4.hex_de.Def_AlgebraicCurve_GluedPic0

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve IsLocalRing ModularCurve
open ModularCurve.NodeLocalized

theorem ModularCurve.NodeLocalized.existsUnique_place_centred_ofNat1728_hasValue_of_crossingPresentation
    {q : ℕ} [Fact q.Prime] {A : ValuationSubring (AlgebraicClosure ℚ)}
    {k : Type*} [Field k] [CharP k q] [IsAlgClosed k] [DecidableEq k] (red : A →+* k)
    (hker : ∀ c : A, red c = 0 ↔ c ∈ IsLocalRing.maximalIdeal A)
    (hq : 5 ≤ q) (ha : (1728 : k) ∈ ssJSet q k)
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ K]
    (ϖ : ↥(coeffSubring A K)) (hϖ : ∀ c : ↥(coeffSubring A K), redRestrict red K c = 0 ↔ ∃ d, c = ϖ * d)
    (eK : ℕ) (ε : ↥(coeffSubring A K)) (hε : IsUnit ε)
    (hqϖ : ((q : ℕ) : ↥(coeffSubring A K)) = ϖ ^ eK * ε)
    (G' H' w : ↥(modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q)))
    (hw : IsUnit w)
    (hGH : G' * H' = (⟨modularEval (1 * q) (coeffSubring A K) (MvPolynomial.C ϖ),
          modularEval_mem_modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q) _⟩ :
          ↥(modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q))) ^ (jWidth (1728 : k) * eK) * w)
    (hmax : ∀ [IsLocalRing ↥(modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q))],
      IsLocalRing.maximalIdeal ↥(modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q)) =
        Ideal.span {(⟨modularEval (1 * q) (coeffSubring A K) (MvPolynomial.C ϖ),
          modularEval_mem_modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q) _⟩ :
          ↥(modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q))), G', H'})
    (heK1 : 1 ≤ eK)
    (hpr1 : (Ideal.span {(⟨modularEval (1 * q) (coeffSubring A K) (MvPolynomial.C ϖ),
          modularEval_mem_modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q) _⟩ :
          ↥(modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q))), G'}).IsPrime)
    (hpr2 : (Ideal.span {(⟨modularEval (1 * q) (coeffSubring A K) (MvPolynomial.C ϖ),
          modularEval_mem_modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q) _⟩ :
          ↥(modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q))), H'}).IsPrime)
    (hnm1 : H' ∉ Ideal.span {(⟨modularEval (1 * q) (coeffSubring A K) (MvPolynomial.C ϖ),
          modularEval_mem_modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q) _⟩ :
          ↥(modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q))), G'})
    (hnm2 : G' ∉ Ideal.span {(⟨modularEval (1 * q) (coeffSubring A K) (MvPolynomial.C ϖ),
          modularEval_mem_modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q) _⟩ :
          ↥(modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q))), H'})
    (hsp1 : Ideal.span {(⟨modularEval (1 * q) (coeffSubring A K) (MvPolynomial.C ϖ),
          modularEval_mem_modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q) _⟩ :
          ↥(modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q))), G'} = Ideal.span {(⟨modularEval (1 * q) (coeffSubring A K) (MvPolynomial.C ϖ),
          modularEval_mem_modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q) _⟩ :
          ↥(modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q))), (⟨modularEval (1 * q) (coeffSubring A K) (MvPolynomial.X 1 - MvPolynomial.X 0 ^ q),
          modularEval_mem_modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q) _⟩ :
          ↥(modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q)))})
    (hsp2 : Ideal.span {(⟨modularEval (1 * q) (coeffSubring A K) (MvPolynomial.C ϖ),
          modularEval_mem_modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q) _⟩ :
          ↥(modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q))), H'} = Ideal.span {(⟨modularEval (1 * q) (coeffSubring A K) (MvPolynomial.C ϖ),
          modularEval_mem_modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q) _⟩ :
          ↥(modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q))), (⟨modularEval (1 * q) (coeffSubring A K) (MvPolynomial.X 0 - MvPolynomial.X 1 ^ q),
          modularEval_mem_modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q) _⟩ :
          ↥(modularLocalizedAtPoint (1 * q) (coeffSubring A K) (redRestrict red K) (1728 : k) ((1728 : k) ^ q)))}) :
∀ Gf : ↥(modularFunctionFieldBar (1 * q)),
      (Gf : LaurentSeries (AlgebraicClosure ℚ)) = (G' : LaurentSeries (AlgebraicClosure ℚ)) →
        ∀ c : A, c ∈ IsLocalRing.maximalIdeal A →
          (∃ m, m ∈ IsLocalRing.maximalIdeal A ∧ c * m = ((q : ℕ) : A) ^ 2) →
            ∃! W : Place (AlgebraicClosure ℚ) ↥(modularFunctionFieldBar (1 * q)),
              ((∃ x : A, red x = (1728 : k) ∧
              0 < W.ord ((⟨coeffEmb (AlgebraicClosure ℚ) jq,
              coeffEmb_mem_laurentBaseChange (AlgebraicClosure ℚ)
              (modularFunctionField_le_full (1 * q) (jq_mem (1 * q)))⟩ : modularFunctionFieldBar (1 * q)) - algebraMap (AlgebraicClosure ℚ) (modularFunctionFieldBar (1 * q)) (x : AlgebraicClosure ℚ))) ∧
              (∃ y : A, red y = (1728 : k) ^ q ∧
              0 < W.ord ((⟨coeffEmb (AlgebraicClosure ℚ) (qExpand ℚ (1 * q) jq),
              coeffEmb_mem_laurentBaseChange (AlgebraicClosure ℚ)
              (jqd_mem_full (1 * q) (dvd_refl (1 * q)))⟩ : modularFunctionFieldBar (1 * q)) - algebraMap (AlgebraicClosure ℚ) (modularFunctionFieldBar (1 * q)) (y : AlgebraicClosure ℚ)))) ∧
              W.HasValue Gf (c : AlgebraicClosure ℚ) := by sorry
