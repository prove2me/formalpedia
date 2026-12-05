-- Prove2me | Theorems.hex_90.hex_06.Thm_WeilConjectures_Etale_B7_nonempty_section_away
-- name    : WeilConjectures.Etale.B7.nonempty_section_away
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:03.472604+00:00
-- url     : https://prove2.me/theorems/9006c89a-9e64-56b6-b087-5706e15b0ee1
-- title:
--   Finite étale faithfully flat algebras over a localization of a quotient have a section
-- statement:
--   Let $R$ be an integrally closed domain whose fraction field $K$ is separably closed, $\pi:R\to S$ a surjective ring map and $h\in S$. Every finite, étale, faithfully flat $S[1/h]$-algebra $C$ admits an $S[1/h]$-algebra map $C\to S[1/h]$.
-- source:
--   Auxiliary lemma of this formalization towards Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 82.7 (tag 09ZI, Gabber): for a henselian pair $(A,I)$ and a torsion sheaf $F$, $H^q(\operatorname{Spec}A,F)=H^q(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Polynomial TensorProduct
universe u
variable {R K : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K]
  [Algebra R K] [IsFractionRing R K] [IsSepClosed K]
variable (K)
include K

theorem WeilConjectures.Etale.B7.nonempty_section_away {S : Type u} [CommRing S] (π : R →+* S)
    (hπ : Function.Surjective π) (h : S) {C : Type u} [CommRing C]
    [Algebra (Localization.Away h) C] [Algebra.Etale (Localization.Away h) C]
    [Module.Finite (Localization.Away h) C] [Module.FaithfullyFlat (Localization.Away h) C] :
    Nonempty (C →ₐ[Localization.Away h] Localization.Away h) := by sorry
