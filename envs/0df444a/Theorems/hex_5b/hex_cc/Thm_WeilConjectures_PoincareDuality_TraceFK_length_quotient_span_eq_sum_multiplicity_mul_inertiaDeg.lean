-- Prove2me | Theorems.hex_5b.hex_cc.Thm_WeilConjectures_PoincareDuality_TraceFK_length_quotient_span_eq_sum_multiplicity_mul_inertiaDeg
-- name    : WeilConjectures.PoincareDuality.TraceFK.length_quotient_span_eq_sum_multiplicity_mul_inertiaDeg
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:51.107233+00:00
-- url     : https://prove2.me/theorems/5bccb67e-dc6e-565c-a93f-7dc3e3d4afb9
-- title:
--   Length of a principal quotient of a finite Dedekind algebra over a DVR
-- statement:
--   For $A$ a DVR, $B$ a finite torsion-free Dedekind $A$-algebra and $x\in B\setminus\{0\}$, the $A$-length of $B/(x)$ is $\sum_{\mathfrak q}\operatorname{mult}_{\mathfrak q}(x)\,f(\mathfrak q)$, over maximal ideals $\mathfrak q$ of $B$ with inertia degrees $f(\mathfrak q)$.
-- source:
--   Stacks Project, Tag 02RT; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open scoped WithZero
open Ideal IsDedekindDomain IsLocalRing Module

theorem WeilConjectures.PoincareDuality.TraceFK.length_quotient_span_eq_sum_multiplicity_mul_inertiaDeg
    {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.IsTorsionFree A B] [Module.Finite A B]
    (x : B) (hx : x ≠ 0) :
    Module.length A (B ⧸ (Ideal.span {x} : Ideal B).restrictScalars A) =
      ∑ᶠ q : HeightOneSpectrum B,
        (multiplicity q.asIdeal (Ideal.span {x}) : ℕ∞) * q.asIdeal.inertiaDeg A := by sorry
