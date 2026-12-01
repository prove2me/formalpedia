-- Prove2me | Theorems.hex_ca.hex_39.Thm_APSCounting893_Main_characteristic_free_linear_noether_normalization
-- name    : APSCounting893.Main.characteristic_free_linear_noether_normalization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T20:34:39.046556+00:00
-- url     : https://prove2.me/theorems/ca397097-1436-5550-9b2f-ac655697479d
-- title:
--   Finite surjective linear Noether normalization in every characteristic
-- statement:
--   Let K be an algebraically closed field and let Y be a nonempty algebraic subset of affine n-space over K. There are an integer r at most n and a matrix A over K such that the linear map $y\mapsto Ay$ restricts to a finite surjective morphism
--   $$
--   Y\longrightarrow\mathbb A_K^r.
--   $$
--   The statement allows reducible Y and imposes no characteristic or separability hypothesis. It supplies the linear normalization and coordinate integrality used in the positive-characteristic geometric extension of the APS argument. Finiteness is expressed through actual coordinate-polynomial module generators, rather than bounded fibers alone.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Lemma 3.15 (linear normalization and integrality) and Remark 6.7 (validity in positive characteristic), printed pp. 13, 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The construction iterates the linear shear and monic relation argument used in linear Noether normalization. Exact underlying proof: J. S. Milne, Algebraic Geometry, version 6.10 (2024), Proposition 2.42, Lemma 2.43, Theorems 2.44–2.45 and Remark 2.47, pp. 52–53, https://www.jmilne.org/math/CourseNotes/AG.pdf.

import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.characteristic_free_linear_noether_normalization {K : Type} [Field K] [IsAlgClosed K] 
    (n : ℕ) (Y : Set (Affine K n)) (hY : RSCapacity.IsAlgSet Y) (hne : Y.Nonempty) :
    ∃ (r : ℕ) (A : Matrix (Fin r) (Fin n) K), r ≤ n ∧
      FiniteMorphism Y (fun i=>∑ j,MvPolynomial.C (A i j)*MvPolynomial.X j) ∧
      evaluate (fun i=>∑ j,MvPolynomial.C (A i j)*MvPolynomial.X j) '' Y = Set.univ := by sorry
