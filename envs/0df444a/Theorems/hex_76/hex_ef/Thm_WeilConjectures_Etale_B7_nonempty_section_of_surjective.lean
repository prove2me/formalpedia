-- Prove2me | Theorems.hex_76.hex_ef.Thm_WeilConjectures_Etale_B7_nonempty_section_of_surjective
-- name    : WeilConjectures.Etale.B7.nonempty_section_of_surjective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:04.499469+00:00
-- url     : https://prove2.me/theorems/76ef2e08-47d7-5fe6-995c-d9bffec69cfa
-- title:
--   Finite étale faithfully flat algebras over a quotient of a nice domain have a section
-- statement:
--   Let $R$ be an integrally closed domain whose fraction field $K$ is separably closed and $\pi:R\to S$ a surjective ring map. Every finite, étale, faithfully flat $S$-algebra $C$ admits an $S$-algebra map $C\to S$.
-- source:
--   Auxiliary lemma of this formalization towards Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 82.7 (tag 09ZI, Gabber): for a henselian pair $(A,I)$ and a torsion sheaf $F$, $H^q(\operatorname{Spec}A,F)=H^q(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Polynomial TensorProduct
universe u
variable {R K : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K]
  [Algebra R K] [IsFractionRing R K] [IsSepClosed K]
variable (K)
include K

theorem WeilConjectures.Etale.B7.nonempty_section_of_surjective {S C : Type u} [CommRing S] (π : R →+* S)
    (hπ : Function.Surjective π) [CommRing C] [Algebra S C] [Algebra.Etale S C]
    [Module.Finite S C] [Module.FaithfullyFlat S C] : Nonempty (C →ₐ[S] S) := by sorry
