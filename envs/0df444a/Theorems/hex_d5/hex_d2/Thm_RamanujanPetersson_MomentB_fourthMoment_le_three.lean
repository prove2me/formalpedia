-- Prove2me | Theorems.hex_d5.hex_d2.Thm_RamanujanPetersson_MomentB_fourthMoment_le_three
-- name    : RamanujanPetersson.MomentB.fourthMoment_le_three
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-17T19:53:28.303494+00:00
-- url     : https://prove2.me/theorems/d5d28ba2-4df7-5614-a919-508452951f47
-- title:
--   Katz's fourth-moment bound: in characteristic 2 the monodromy of Katz's auxiliary sheaf G on the plane of a self-dual F has fourth moment M4 <= 3 (moment reduction discharged)
-- statement:
--   Katz's fourth-moment bound for the monodromy of his auxiliary sheaf, characteristic 2 (N. M. Katz, L-functions and monodromy: four lectures on Weil II, pp. 32-35).
--
--   Let F_q be a finite field of characteristic p, K an algebraically closed algebraic extension of F_q, l a prime different from p, and Λ a finite self-injective local ring killed by l^m (m > 0). Let ψ be a nontrivial additive character of F_q with values in Λ, F a lisse sheaf of Λ-modules on the affine line over K with finite projective local values and free stalks at closed points, N > 3 prime to p, and assume the upper ramification group G^N at infinity acts trivially on F. Let G = R^1 pr_!(pr_T^* F ⊗ L_ψ(T^N + z_0 T + z_1 T^3)) be Katz's auxiliary sheaf on the plane A^2 = Spec K[z_0, z_1] and Gbar the same with F^∨ and -ψ. Assume: for all a, b in K, H^1_c(A^1, F ⊗ L_ψ(T^N + aT + bT^3)) is free of rank r; Gbar has free stalks at closed points; G is lisse with finite projective local values; F^∨ ⊗ F has free stalks at closed points; V is a closed subscheme of A^4 on which T_0 + T_1 - T_2 - T_3 and T_0^3 + T_1^3 - T_2^3 - T_3^3 vanish and outside of which every closed point has one of them nonzero.
--
--   Let O be a discrete valuation ring with finite residue field of size q' and fraction field L, with Λ = O/m^n (algebraMap O → Λ onto, with kernel m^n). Suppose |H^2_c(A^1, F^∨ ⊗ F)| ≤ |Λ| · q'^t (and it maps onto Λ), and n > 3t(2 + q'^t). Let r : π_1(A^2) → GL_d(O) reduce mod m^n to the monodromy representation of G on its generic stalk in a basis b.
--
--   If 2 = 0 in K and F is self-dual (an isomorphism F^∨ ≅ F is given), then the fourth moment M4 of the subgroup r(π_1) of GL_d(L), i.e. the dimension of the space of linear maps End(L^d) → End(L^d) commuting with conjugation by every element of r(π_1) (= dim (V ⊗ V ⊗ V^∨ ⊗ V^∨)^G), is at most 3.
--
--   This is S4-MomentA's moment reduction (published as RamanujanPetersson.MomentA.fourthMoment_hcIso) combined with excision on the union Z_0 ∪ Z_1 ∪ Z_2 of the planes T_0 = T_1, T_2 = T_3 and T_0 = T_3, T_1 = T_2 and T_0 = T_2, T_1 = T_3, the Künneth formula on A^2 and the bound on H^2_c(A^1, F^∨ ⊗ F) (self-duality identifies H^2_c(A^1, F ⊗ F) and H^2_c(A^1, F^∨ ⊗ F^∨) with it); no hypothesis of the moment reduction is left.
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_MoB_037`, whose import closure is a library on étale sheaves and their compactly supported cohomology built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms).
--
--   `EtSh Λ X` is the category of sheaves of `Λ`-modules on the small étale site of the scheme `X`, with the tensor product `⊗` (sheafified), `pull f Λ` / `push f Λ` the inverse / direct image functors, `dualSh F` the dual sheaf and `unitSh` the constant sheaf `Λ`. `IsLisseProj Λ F`: étale locally `F` is the constant sheaf on a finite projective `Λ`-module. `A1 K` is the affine line over `Spec K` and `An K k` the affine space `A^k` built as an iterated fibre product of affine lines (coordinates `T_0, ..., T_{k-1}`, `An.toSpecK K k` its structure map); `AnP K 2 = Spec K[z₀, z₁]` and `a2Iso K : An K 2 ≅ Spec (MvPolynomial (Fin 2) K)` identifies the two models of the plane. For a compactification `c` (an open immersion into a proper scheme over the base; `A1.cpt K`, `An.cpt K k` are the standard ones by towers of projective lines), `c.Hc Λ Set.univ F n` is `H^n_c = H^n(P, i_* j_! F)` for the compactification `X → Z → P` (`j` open, `i` closed, `P` proper).
--
--   `auxR Fq K Λ ψ F N e 1` is `R^1 pr_!(L_ψ(T^N + z₀T + z₁T^e) ⊗ pr_T^* F)` on `AnP K 2` (relative `H^1_c` along the base change of `A1.cpt K`), and `auxRbar Fq K Λ ψ F N e` is the same with `-(T^N + z₀T + z₁T^e)` and `dualSh F`. `L_ψ(f)` (`Lpsi`) is the Artin-Schreier sheaf: the pullback of `L_ψ` on `A^1` over `Fq` along the map given by the function `f`. `K4C Fq K Λ ψ F N e r`: for all `a b : K`, `H^1_c(A^1_K, F ⊗ L_ψ(T^N + aT + bT^e))` has a `Λ`-basis indexed by `Fin r`. `FreeClosedStalks Λ G`: the geometric stalks of `G` at closed points are free and finite. `EtH2W.UpperTriv K F v`: for every prime of the integral closure over `∞`, the upper ramification group `G^v` acts trivially on the generic stalk of `F` through some finite level.
--
--   `anSum K P 4 = Σ_j P_j(T_j)` and `sgnN K a = (a, a, -a, -a, ...)`, so `anSum K (sgnN K X) 4 = T_0 + T_1 - T_2 - T_3` and `anSum K (sgnN K (X ^ 3)) 4 = T_0^3 + T_1^3 - T_2^3 - T_3^3`; the hypotheses `hV1`, `hV2` say these two functions pull back to `0` on `V`, and `hV` that a closed point of `A^4` outside the image of `iV` lies in one of their basic opens. `H2Bound K Λ F B`: `H^2_c(A^1, dualSh F ⊗ F)` is finite, maps onto `Λ` and has at most `|Λ| · B` elements. `Pi1 A FK` is the étale fundamental group of `Spec A` (`A = K[z_0, z_1]`, `FK` its fraction field), `EssSurj.fibRep A FK G _ γ` the action of `γ` on the generic stalk `stalk Λ G (genPt A)`, `redGL S r` the reduction of `r : Pi1 → GL d O` along `O → S` and `(redGL L r).range` the image of `r` in `GL d L`. `Larsen.M4 H = dim_L {φ : End(L^d) →ₗ End(L^d) | φ(g x g⁻¹) = g φ(x) g⁻¹ for g ∈ H}`, the fourth absolute moment of `H`. The hypothesis `hψ` makes `ψ` nontrivial; `[ExpChar K p] [PerfectRing K p]` record the characteristic; `hGe` fixes `G` to be Katz's sheaf `auxR Fq K Λ ψ F N 3 1`; `h2 : (2 : K) = 0` is characteristic 2 and `eF : dualSh F ≅ F` makes `F` self-dual.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment of the auxiliary sheaf G, pp. 29-35); M. Larsen, The normal distribution as a limit of generalized Sato-Tate measures (the fourth-moment alternative); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.

import Mathlib
import Definitions.hex_a6.hex_05.Def_RPLib_FX_MoB_037
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial IsLocalRing
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.MomentA RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.MomentB

theorem RamanujanPetersson.MomentB.fourthMoment_le_three
    (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
    [Field K] [IsAlgClosed K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] [ExpChar K p] [PerfectRing K p]
    (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ] [Module.Injective Λ Λ]
    (ψ : AddChar Fq Λ) (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (hlp : l ≠ p) (m : ℕ) (hm : 0 < m)
    (hΛ' : ((l ^ m : ℕ) : Λ) = 0) (F : EtSh Λ (A1 K)) (hF : IsLisseProj Λ F)
    (hFr : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
      ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj F)))
    (N : ℕ) (hN : 1 < N) (hpN : ¬ ringChar Fq ∣ N) (hψ : ∃ a, IsUnit (ψ a - 1))
    (hFb : RamanujanPetersson.EtH2W.UpperTriv K F (N : ℚ))
    (FK : Type) [Field FK] [Algebra (MvPolynomial (Fin 2) K) FK] [IsFractionRing (MvPolynomial (Fin 2) K) FK]
(h2 : (2 : K) = 0) (eF : dualSh F ≅ F) (he : 3 < N) (r0 : ℕ)
    (hK : RamanujanPetersson.AuxSheaf.K4C Fq K Λ ψ F N 3 r0) (hRG : C4.FreeClosedStalks Λ (RamanujanPetersson.EtCupB.auxRbar Fq K Λ ψ F N 3))
    {V : Scheme.{0}} [IsNoetherian V] (iV : V ⟶ An K 4) [IsClosedImmersion iV]
    [LocallyOfFiniteType (iV ≫ An.toSpecK K 4)] (hV1 : iV.appTop.hom (anSum K (sgnN K X) 4) = 0)
    (hV2 : iV.appTop.hom (anSum K (sgnN K (X ^ 3)) 4) = 0)
    (hV : ∀ x : An K 4, IsClosed ({x} : Set (An K 4)) → x ∉ Set.range iV →
      x ∈ (An K 4).basicOpen (anSum K (sgnN K X) 4) ∨ x ∈ (An K 4).basicOpen (anSum K (sgnN K (X ^ 3)) 4))
    {G : EtSh Λ (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))} (hGe : G = RamanujanPetersson.AuxSheaf.auxR Fq K Λ ψ F N 3 1)
    (hG : IsLisseProj Λ G) (hD : C4.FreeClosedStalks Λ (dualSh F ⊗ F))
    {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
    [IsFractionRing O L] [Finite (O ⧸ maximalIdeal O)] [Algebra O Λ]
    (hsur : Function.Surjective (algebraMap O Λ)) {n t : ℕ}
    (hc : 3 * (t * (2 + Nat.card (O ⧸ maximalIdeal O) ^ t)) < n)
    (hkill : ∀ a ∈ maximalIdeal O ^ n, algebraMap O Λ a = 0)
    (hker : ∀ a, algebraMap O Λ a = 0 → a ∈ maximalIdeal O ^ n)
    (hB : H2Bound K Λ F (Nat.card (O ⧸ maximalIdeal O) ^ t))
    {d : Type} [Fintype d] [DecidableEq d]
    (b : Module.Basis d Λ (stalk Λ G (genPt (MvPolynomial (Fin 2) K))))
    (r : Pi1 (MvPolynomial (Fin 2) K) FK →* GL d O)
    (hσ : ∀ γ, LinearMap.toMatrix b b
      (EssSurj.fibRep (MvPolynomial (Fin 2) K) FK G hG.isLisse γ) =
        (redGL Λ r γ : Matrix d d Λ)) :
    RamanujanPetersson.Larsen.M4 (redGL L r).range ≤ 3 := by
  sorry
