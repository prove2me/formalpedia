-- Prove2me | Theorems.hex_96.hex_a8.Thm_APSCounting893_Main_field_reduced_aps_sampling_success
-- name    : APSCounting893.Main.field_reduced_aps_sampling_success
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T08:07:33.456366+00:00
-- url     : https://prove2.me/theorems/96a89c30-d5d4-5e3f-88ef-56c82f6fff67
-- title:
--   The actual reduced APS resultant test succeeds with probability at least 11/12 in every characteristic
-- statement:
--   Let $K$ be a countable field and let $F:K^n\to K^{n+1}$ have $n\ge1$ and image-closure dimension $n$ over $\overline K$. Let $D\ge2$ bound the coordinate degrees, put $N=2n+1$ and $D_*=(N+1)(2N+1)D^N$, and let $B\subseteq K$ be a finite nonempty grid with $|B|\ge48D_*$. Sample every coefficient of the normalization shear, line direction and output form independently and uniformly from $B$. For the actual normalized auxiliary resultant, with every graph and line equation homogenized to degree $D$,
--   $$
--   \Pr\!\left[
--   (\operatorname{TC}_{t}\operatorname{TC}_{w}\operatorname{TC}_{\epsilon}R_\theta)(0)=0
--   \iff 0\in\overline{F(\overline K^{\,n})}^{\mathrm{Zar}}
--   \right]\ge\frac{11}{12}.
--   $$
--   This proves the source's conditional reduced-instance success bound over finite as well as characteristic-zero coefficient fields. It uses the actual resultant, without assuming the sampled parameters satisfy geometric promises.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 6.2 equations (6.2)–(6.4), printed pp. 24–25, and the reduced-instance error allocation in the proof of Theorem 1.3, printed p. 26; finite-field sampling in Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_5b.hex_1f.Def_APSCounting893_Main_FieldSymbolicAuxiliaryResultantData
import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.field_reduced_aps_sampling_success
    (K : Type) [Field K] [Countable K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (D : ℕ)
    (hn : 0 < n) (hD : 2 ≤ D) (hF : ∀ i,(F i).totalDegree ≤ D)
    (hDim : RSCapacity.algDim (imageClosure (fun j =>
      MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (F j))) =
        ((n : ℕ∞) : WithBot ℕ∞))
    (B : Finset K) (hB : B.Nonempty)
    (hSize : 48 * ((n+(n+1))+1) * (2*(n+(n+1))+1) * D^(n+(n+1)) ≤ B.card) :
    (Set.ncard {theta : Fin (n+n+(n+1)) → {q // q ∈ B} |
      ((MvPolynomial.eval (fun _ : Fin 4 => (0 : K))
        (nestedTrailing [0,1,2]
          (auxiliaryResultant F
            (fun i => (theta ((i.castAdd n).castAdd (n+1))).val)
            (fun i => (theta ((i.natAdd n).castAdd (n+1))).val)
            (fun i => (theta (i.natAdd (n+n))).val) (fun _ => D)))) = 0 ↔
        (0 : Affine (AlgebraicClosure K) (n+1)) ∈ imageClosure
          (fun j => MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (F j)))} : ℝ) /
      (Fintype.card (Fin (n+n+(n+1)) → {q // q ∈ B}) : ℝ) ≥ (11:ℝ)/12 := by sorry
