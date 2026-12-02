-- Prove2me | Theorems.hex_b6.hex_fd.Thm_APSCounting893_Main_field_symbolic_resultant_criterion
-- name    : APSCounting893.Main.field_symbolic_resultant_criterion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T08:00:50.189557+00:00
-- url     : https://prove2.me/theorems/b6fdc6ca-7c0b-511b-90a9-717c446a0248
-- title:
--   The actual symbolic resultant APS identity over countable fields in every characteristic
-- statement:
--   Let $k$ be a countable field, let $F:k^n\to k^{n+1}$ be a polynomial tuple with $n\ge1$, and assume that its image closure over $\overline{k}$ has dimension $n$. Choose a common homogenizing degree $D\ge2$ bounding all coordinate degrees. Form the actual normalized symbolic resultant with independent parameters $\Theta$ for the projection, direction and output form. Then
--   $$
--   0\in\overline{F(\overline{k}^{\,n})}^{\mathrm{Zar}}
--   \iff
--   (\operatorname{TC}_{t}\operatorname{TC}_{w}\operatorname{TC}_{\epsilon}R_{\Theta})(\Theta,0)=0
--   \quad\text{in }k[\Theta].
--   $$
--   This is the symbolic identity (6.2), including finite coefficient fields. The resultant is the actual one defined from the graph equations, homogeneous perturbations and quadratic infinity filter. No factorization or correctness predicate is assumed.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 6.2 equation (6.2), printed p. 24, derived from Theorem 5.3 equation (5.6), printed p. 22; extension in Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_5b.hex_1f.Def_APSCounting893_Main_FieldSymbolicAuxiliaryResultantData
import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.field_symbolic_resultant_criterion
    (k : Type) [Field k] [Countable k] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) k) (D : ℕ)
    (hn : 0 < n) (hD : 2 ≤ D) (hF : ∀ i,(F i).totalDegree ≤ D)
    (hDim : RSCapacity.algDim (imageClosure (fun j =>
      MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (F j))) =
        ((n : ℕ∞) : WithBot ℕ∞)) :
    (0 : Affine (AlgebraicClosure k) (n+1)) ∈ imageClosure (fun j =>
      MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (F j)) ↔
      MvPolynomial.eval₂Hom MvPolynomial.C
        (Fin.addCases MvPolynomial.X (fun _ : Fin 4 => 0))
        (nestedTrailing (List.ofFn (fun i : Fin 3 => i.castSucc.natAdd (n+n+(n+1))))
          (fieldSymbolicAuxiliaryResultant F (fun _ => D))) = 0 := by sorry
