-- Prove2me | Theorems.hex_a1.hex_df.Thm_RamanujanPetersson_MomentA_fourthMoment_hcIso
-- name    : RamanujanPetersson.MomentA.fourthMoment_hcIso
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-17T09:34:08.760085+00:00
-- url     : https://prove2.me/theorems/a1dfcde1-470c-5194-a8b0-e2a068afe325
-- title:
--   Katz's moment reduction: H^n_c of the fourth moment G (x) G (x) Gbar (x) Gbar of Katz's auxiliary sheaf on the plane is isomorphic to H^n_c of an explicit sheaf supported on a subvariety V of A^4
-- statement:
--   Let $\mathbb F_q$ be a finite field of characteristic $p$, $K$ an algebraic closure of $\mathbb F_q$ (any algebraically closed field algebraic over $\mathbb F_q$), $\ell \ne p$ a prime, $\Lambda$ a finite local ring with $\ell^m \Lambda = 0$, and $\psi : \mathbb F_q \to \Lambda^\times$ an additive character with $\psi(a) - 1$ a unit for some $a$. Let $\mathcal F$ be a lisse sheaf of finite projective $\Lambda$-modules on $\mathbb A^1_K$, and let $N > 1$, $e < N$ be integers with $p \nmid N$, such that the upper-numbering ramification group $G_\infty^{N}$ at $\infty$ acts trivially on $\mathcal F$. On $\mathbb A^2 = \operatorname{Spec} K[a, b]$ consider Katz's auxiliary sheaves
--   $$\mathcal G = R^1 \mathrm{pr}_!\big(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e)\big), \qquad \overline{\mathcal G} = R^1 \mathrm{pr}_!\big(\mathrm{pr}_T^*\mathcal F^\vee \otimes \mathcal L_\psi(-(T^N + aT + bT^e))\big),$$
--   where $\mathrm{pr} : \mathbb A^1_T \times \mathbb A^2 \to \mathbb A^2$. Assume that for some $r$ every fibre $H^1_c(\mathbb A^1_K, \mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$, $a, b \in K$, is a free $\Lambda$-module of rank $r$, and that the stalks of $\overline{\mathcal G}$ at closed points are free of finite rank. Let $i : V \to \mathbb A^4 = \operatorname{Spec} K[T_0, T_1, T_2, T_3]$ be a closed immersion of finite type with $V$ noetherian, such that $T_0 + T_1 - T_2 - T_3$ and $T_0^e + T_1^e - T_2^e - T_3^e$ vanish on $V$ and every closed point of $\mathbb A^4$ at which both vanish lies in $V$.
--
--   Then for every $n$ there is an isomorphism of $\Lambda$-modules (Katz's reduction of the fourth moment)
--   $$H^n_c\big(\mathbb A^2_K, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G}\big) \cong H^n_c\big(\mathbb A^4_K, i_* i^*\big(\mathcal L_\psi(T_0^N + T_1^N - T_2^N - T_3^N) \otimes T_0^*\mathcal F \otimes T_1^*\mathcal F \otimes T_2^*\mathcal F^\vee \otimes T_3^*\mathcal F^\vee\big)\big).$$
--   The proof is Katz's: four Leray steps along $\mathbb A^6 = \mathbb A^4 \times \mathbb A^2 \to \mathbb A^2$ (each a projection formula for one $R^1\mathrm{pr}_!$, the other $R^q\mathrm{pr}_!$ vanishing), a second Leray step along $\mathbb A^6 \to \mathbb A^4$, and Fourier orthogonality $H^*_c(\mathbb A^2, \mathcal L_\psi(\alpha a + \beta b)) = 0$ for $(\alpha, \beta) \ne 0$, which kills everything off $V$ and leaves $H^4_c(\mathbb A^2, \Lambda) \cong \Lambda$ over $V$.
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_MoA_034`, whose import closure is a library on étale sheaves and their compactly supported cohomology built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms).
--
--   `EtSh Λ X` is the category of sheaves of `Λ`-modules on the small étale site of the scheme `X`, with the tensor product `⊗` (sheafified), `pull f Λ` / `push f Λ` the inverse / direct image functors, `dualSh F` the dual sheaf and `unitSh` the constant sheaf `Λ`. `IsLisseProj Λ F`: étale locally `F` is the constant sheaf on a finite projective `Λ`-module. `A1 K` is the affine line over `Spec K` and `An K k` the affine space `A^k` built as an iterated fibre product of affine lines (coordinates `T_0, ..., T_{k-1}`, `An.toSpecK K k` its structure map); `AnP K 2 = Spec K[z₀, z₁]` and `a2Iso K : An K 2 ≅ Spec (MvPolynomial (Fin 2) K)` identifies the two models of the plane. For a compactification `c` (an open immersion into a proper scheme over the base; `A1.cpt K`, `An.cpt K k` are the standard ones by towers of projective lines), `c.Hc Λ Set.univ F n` is `H^n_c = H^n(P, i_* j_! F)` for the compactification `X → Z → P` (`j` open, `i` closed, `P` proper) and `hcMod c F n` is this `Λ`-module as an object of `ModuleCat Λ`; the conclusion `Nonempty (_ ≅ _)` says the two modules are isomorphic.
--
--   `auxR Fq K Λ ψ F N e 1` is `R^1 pr_!(L_ψ(T^N + z₀T + z₁T^e) ⊗ pr_T^* F)` on `AnP K 2` (relative `H^1_c` along the base change of `A1.cpt K`), and `auxRbar Fq K Λ ψ F N e` is the same with `-(T^N + z₀T + z₁T^e)` and `dualSh F`. `L_ψ(f)` (`Lpsi`) is the Artin-Schreier sheaf: the pullback of `L_ψ` on `A^1` over `Fq` along the map given by the function `f`. `K4C Fq K Λ ψ F N e r`: for all `a b : K`, `H^1_c(A^1_K, F ⊗ L_ψ(T^N + aT + bT^e))` has a `Λ`-basis indexed by `Fin r`. `FreeClosedStalks Λ G`: the geometric stalks of `G` at closed points are free and finite. `EtH2W.UpperTriv K F v`: for every prime of the integral closure over `∞`, the upper ramification group `G^v` acts trivially on the generic stalk of `F` through some finite level.
--
--   `anSum K P 4 = Σ_j P_j(T_j)`, `sgnN K a = (a, a, -a, -a, ...)` and `momM K Λ F = (F, F, dualSh F, dualSh F, ...)`, so `anSum K (sgnN K X) 4 = T_0 + T_1 - T_2 - T_3` and `anSum K (sgnN K (X ^ e)) 4 = T_0^e + T_1^e - T_2^e - T_3^e`. `coefW Fq K Λ ψ P M 4 = L_ψ(anSum K P 4) ⊗ ⊗_j T_j^*(M j)`. The hypotheses `hV1`, `hV2` say these two functions pull back to `0` on `V`, and `hV` that a closed point of `A^4` outside the image of `iV` lies in one of their basic opens. The hypothesis `hψ` makes `ψ` nontrivial; `[ExpChar K p] [PerfectRing K p]` record the characteristic.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment of the auxiliary sheaf G and its reduction to the subvariety V, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980)

import Mathlib
import Definitions.hex_53.hex_24.Def_RPLib_FX_MoA_034
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.AuxSheaf
  RamanujanPetersson.EtCupB RamanujanPetersson.EtPD2B RamanujanPetersson.EtPBC.C4 RamanujanPetersson.MomentA

theorem RamanujanPetersson.MomentA.fourthMoment_hcIso
    (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
    [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ]
    (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0)
    (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0) (F : EtSh Λ (A1 K)) (N e : ℕ)
    (hF : IsLisseProj Λ F) (hN : 1 < N) (he : e < N) (hpN : ¬ ringChar Fq ∣ N)
    (hψ : ∃ a, IsUnit (ψ a - 1)) (hFb : RamanujanPetersson.EtH2W.UpperTriv K F (N : ℚ))
    (r : ℕ) (hK : K4C Fq K Λ ψ F N e r) (hRG : FreeClosedStalks Λ (auxRbar Fq K Λ ψ F N e))
    {V : Scheme.{0}} [IsNoetherian V] (iV : V ⟶ An K 4) [IsClosedImmersion iV]
    [LocallyOfFiniteType (iV ≫ An.toSpecK K 4)]
    (hV1 : iV.appTop.hom (anSum K (sgnN K X) 4) = 0)
    (hV2 : iV.appTop.hom (anSum K (sgnN K (X ^ e)) 4) = 0)
    (hV : ∀ x : An K 4, IsClosed ({x} : Set (An K 4)) → x ∉ Set.range iV →
      x ∈ (An K 4).basicOpen (anSum K (sgnN K X) 4) ∨
        x ∈ (An K 4).basicOpen (anSum K (sgnN K (X ^ e)) 4))
    (n : ℕ) :
    Nonempty (hcMod (An.cpt K 2) ((pull (a2Iso K).hom Λ).obj
        (((auxR Fq K Λ ψ F N e 1 ⊗ auxR Fq K Λ ψ F N e 1) ⊗ auxRbar Fq K Λ ψ F N e) ⊗
          auxRbar Fq K Λ ψ F N e)) n ≅
      hcMod (An.cpt K 4) ((push iV Λ).obj ((pull iV Λ).obj
        (coefW Fq K Λ ψ (sgnN K (X ^ N)) (momM K Λ F) 4))) n) := by
  sorry
