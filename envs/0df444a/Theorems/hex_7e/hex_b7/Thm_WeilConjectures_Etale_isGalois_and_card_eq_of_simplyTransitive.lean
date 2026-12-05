-- Prove2me | Theorems.hex_7e.hex_b7.Thm_WeilConjectures_Etale_isGalois_and_card_eq_of_simplyTransitive
-- name    : WeilConjectures.Etale.isGalois_and_card_eq_of_simplyTransitive
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:30.776393+00:00
-- url     : https://prove2.me/theorems/7eb75443-5e6e-5608-99f7-409412986b8c
-- title:
--   A simply transitive group of automorphisms gives a Galois extension
-- statement:
--   Let $S$ be a domain with fraction field $K$, $E$ a domain integral over $S$ with $L=\operatorname{Frac}E$ finite separable over $K$, $\Omega$ an algebraically closed field over $K$, and $G$ a finite group acting on $E$ by $S$-automorphisms ($\tau$). If there is $\varphi_0:E\to\Omega$ such that every $S$-algebra map $\psi:E\to\Omega$ is $\varphi_0\circ\tau(g)$ for a unique $g\in G$, then $L/K$ is Galois and $|G|=[L:K]$.
-- source:
--   Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Section 7, discussion of Galois covers (tag 03SF), p. 16. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem WeilConjectures.Etale.isGalois_and_card_eq_of_simplyTransitive
    (S K E L Ω : Type) [CommRing S] [IsDomain S] [Field K] [Algebra S K] [IsFractionRing S K]
    [CommRing E] [IsDomain E] [Algebra S E] [Algebra.IsIntegral S E]
    [Field L] [Algebra E L] [IsFractionRing E L] [Algebra S L] [IsScalarTower S E L]
    [Algebra K L] [IsScalarTower S K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra S Ω] [IsScalarTower S K Ω]
    (G : Type*) [Group G] [Finite G] (τ : G →* (E ≃ₐ[S] E)) (φ₀ : E →ₐ[S] Ω)
    (hst : ∀ ψ : E →ₐ[S] Ω, ∃! g : G, ψ = φ₀.comp (τ g).toAlgHom) :
    IsGalois K L ∧ Nat.card G = Module.finrank K L := by sorry
