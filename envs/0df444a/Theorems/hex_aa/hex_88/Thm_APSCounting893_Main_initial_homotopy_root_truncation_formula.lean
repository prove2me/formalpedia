-- Prove2me | Theorems.hex_aa.hex_88.Thm_APSCounting893_Main_initial_homotopy_root_truncation_formula
-- name    : APSCounting893.Main.initial_homotopy_root_truncation_formula
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T23:44:40.276127+00:00
-- url     : https://prove2.me/theorems/aa887041-58f0-5f22-a0b9-a267d5710cc6
-- title:
--   Explicit finite polynomial truncations of selected initial-system lifts
-- statement:
--   Let $A_0,\ldots,A_{n-1}\subset\mathbb Q$ be pairwise disjoint finite sets, choose $c_i\in A_i$, and let $r$ be the coefficient vector below the leading coefficient of $\prod_i(Z-c_i)$. For any polynomial system $F:\mathbb Q^n\to\mathbb Q^n$, define
--   $$G_i(x)=\prod_{k\in A_i}\left(k^n+\sum_{j<n}k^jx_j\right),\quad
--   H(t,x)=(1-t)G(x)+tF(x),\quad J=DG(r),\quad Q(t,x)=J^{-1}H(t,x+r).$$
--   Put $\Delta=\det D_xQ$. There exists an actual formal-series solution $\rho$ with $\rho(0)=r$ and $H(t,\rho)=0$ such that, for every $M\ge0$ and coordinate $i$, its finite truncation is the polynomial with coefficients
--   $$\tau_{M+1}\rho_i(t)=\sum_{N=0}^Mt^N\left(
--   \mathbf1_{N=0}r_i+
--   \sum_{\substack{b\in\mathbb N^n\\|b|\le2N}}
--   (-1)^{|b|}[t^Nx^b]\left(x_i\prod_j(Q_j-x_j)^{b_j}\Delta\right)\right).$$
--
--   The formal theorem fixes $M$ and constructs such a root with the displayed truncations. All quantities in the finite expression are the actual initial coordinates, actual inverse Jacobian, joint polynomial system, and its determinant. This is the finite algebraic root expression used by the source's root circuit.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Definition 5.1 and Lemmas 5.2–5.4, printed pp. 33–35 (PDF pp. 35–37), Definitions 5.5 and 5.8 and Lemmas 5.7, 5.9, 5.11, printed pp. 35–39 (PDF pp. 37–41), https://arxiv.org/pdf/2602.17904. This proves the actual finite root expression; the uniform circuit realization in Lemma 5.11 is a subsequent computational assertion. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Trunc
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.initial_homotopy_root_truncation_formula {n : ℕ}
    (A : Fin n → Finset ℚ) (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (c : Fin n → ℚ) (hc : ∀ i,c i∈A i)
    (F : Fin n → MvPolynomial (Fin n) ℚ) (M : ℕ) :
    let r:=initialRootCoordinates c
    let G : Fin n → MvPolynomial (Fin n) ℚ:=fun i=>initialAffineSystemEquation (A i)
    let J : Matrix (Fin n) (Fin n) ℚ:=Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))
    let H : Fin n → MvPolynomial (Fin n) (Polynomial ℚ):=fun i=>
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G i)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i)
    let B : Matrix (Fin n) (Fin n) (Polynomial ℚ):=Matrix.of (fun i j=>Polynomial.C (J⁻¹ i j))
    let Q:=shiftScalePolynomialSystem H (fun j=>Polynomial.C (r j)) B
    let P : Fin n → MvPolynomial (Fin (n+1)) ℚ:=fun i=>MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
      (fun k : Fin n=>MvPolynomial.X k.succ) (Q i)
    let Delta:=(Matrix.of (fun a j : Fin n=>MvPolynomial.pderiv j.succ (P a))).det
    ∃ rho : Fin n → PowerSeries ℚ,
      (∀ i,PowerSeries.constantCoeff (rho i)=r i) ∧
      (∀ i,MvPolynomial.aeval rho (H i)=0) ∧
      ∀ i,PowerSeries.trunc (M+1) (rho i)=
        ∑ N∈Finset.range (M+1),Polynomial.monomial N
          ((if N=0 then r i else 0)+
            ∑ b : Fin n → Fin (2*N+1),
              if (∑ j : Fin n,(b j).val) ≤ 2*N then
                (-1 : ℚ)^(∑ j : Fin n,(b j).val)*
                  (MvPolynomial.X i.succ*(∏ j : Fin n,(P j-MvPolynomial.X j.succ)^((b j).val))*Delta).coeff
                    (Finsupp.single 0 N+
                      (Finsupp.onFinset Finset.univ (fun j=>(b j).val)
                        (by intro j hj;exact Finset.mem_univ j)).mapDomain Fin.succ)
              else 0) := by sorry
