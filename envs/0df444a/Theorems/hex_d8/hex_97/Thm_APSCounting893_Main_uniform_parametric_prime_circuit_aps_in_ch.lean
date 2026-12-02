-- Prove2me | Theorems.hex_d8.hex_97.Thm_APSCounting893_Main_uniform_parametric_prime_circuit_aps_in_ch
-- name    : APSCounting893.Main.uniform_parametric_prime_circuit_aps_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T13:17:23.18842+00:00
-- url     : https://prove2.me/theorems/d8972401-85f3-5872-8ee2-aa9c17a6f760
-- title:
--   Uniform CH APS test over a prime-field rational-function field in full image dimension
-- statement:
--   There is one total language in the Counting Hierarchy with the following uniform correctness property. Let $p$ be any prime, present $K=\mathbb F_p$ as the supported quotient by $X$, and let $C$ be a valid division-free circuit over $K$ with inputs $(u,x_1,\ldots,x_r)$ and $r+1$ outputs, where $r>0$. Regard its represented outputs as polynomials $F\in K[u][x_1,\ldots,x_r]^{r+1}$ and then as a polynomial map over $E=K(u)$. If its actual image closure over $\overline E$ has dimension $r$, then
--   $$
--   L(\operatorname{encode}(p,C))\iff
--   0\in\overline{F(\overline E^{\,r})}^{\mathrm{Zar}}.
--   $$
--   The language and hierarchy level precede all inputs. There is no restriction on characteristic, separability, expanded degree, or coefficient size. The dimension hypothesis is a geometric promise; no image-dimension computation is built into it. This interface connects deterministic full-dimensional output projections to the actual parametric resultant trailing test.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Theorem 5.3 (printed p. 22), Section 6.2 and Lemma 6.5 (printed pp. 25–26), Remark 6.7 (printed p. 27), with deterministic Kronecker parameter specialization. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_b0.hex_68.Def_APSCounting893_Main_FiniteFieldReductionCircuit
import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Localization.FractionRing
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.uniform_parametric_prime_circuit_aps_in_ch :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (p : ℕ) (hp : p.Prime) (r : ℕ) (C : ArithmeticCircuit (r+1))
        (hOutput : C.outputs.length=r+1),
        ValidCircuit (primeCoefficientPresentation p hp) C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) → 0<r →
        let K := (primeCoefficientPresentation p hp).Field
        let E := FractionRing (Polynomial K)
        let F := fun j : Fin (r+1) => ((MvPolynomial.renameEquiv K (_root_.finSuccEquiv r)).trans (MvPolynomial.optionEquivRight K (Fin r)))
          (circuitPolynomials (primeCoefficientPresentation p hp) C (Fin.cast hOutput.symm j))
        RSCapacity.algDim (imageClosure (fun j => MvPolynomial.map (algebraMap E (AlgebraicClosure E))
          (MvPolynomial.map (algebraMap (Polynomial K) E) (F j))))=((r : ℕ∞) : WithBot ℕ∞) →
        (L ([false]++(primeCoefficientPresentation p hp).encode++C.encode) ↔
          (0 : Affine (AlgebraicClosure E) (r+1))∈imageClosure (fun j =>
            MvPolynomial.map (algebraMap E (AlgebraicClosure E)) (MvPolynomial.map (algebraMap (Polynomial K) E) (F j)))) := by sorry
