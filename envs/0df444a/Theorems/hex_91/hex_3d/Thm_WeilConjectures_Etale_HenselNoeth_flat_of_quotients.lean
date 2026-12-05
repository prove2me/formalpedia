-- Prove2me | Theorems.hex_91.hex_3d.Thm_WeilConjectures_Etale_HenselNoeth_flat_of_quotients
-- name    : WeilConjectures.Etale.HenselNoeth.flat_of_quotients
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:24.547219+00:00
-- url     : https://prove2.me/theorems/913d0594-5ba3-5e75-87b1-1419fb620b52
-- title:
--   Flatness of a composite of ring maps checked through an adic approximation
-- statement:
--   Let $\psi:B\to S'$ be flat, $\varphi:S'\to T$, with $B,T$ noetherian and $I\subseteq B$ an ideal with $IT$ in the Jacobson radical of $T$. Assume every $t\in T$ is congruent to some $\varphi(s)$ modulo $(IT)^m$ for each $m$, and $\varphi(s)\in(IT)^m$ implies $s\in(IS')^m$. Then $\varphi\circ\psi$ is flat.
-- source:
--   Stacks Project, Tags 0AGV and 06LJ, as cited in the source file; not checked in the PDF in this pass. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open scoped TensorProduct
universe u

theorem WeilConjectures.Etale.HenselNoeth.flat_of_quotients {B S' T : Type u} [CommRing B] [CommRing S'] [CommRing T]
    [IsNoetherianRing B] [IsNoetherianRing T] (ψ : B →+* S') (φ : S' →+* T) (hψ : ψ.Flat)
    (I : Ideal B) (hjac : I.map (φ.comp ψ) ≤ Ideal.jacobson ⊥)
    (h1 : ∀ (m : ℕ) (t : T), ∃ s : S', t - φ s ∈ I.map (φ.comp ψ) ^ m)
    (h2 : ∀ (m : ℕ) (s : S'), φ s ∈ I.map (φ.comp ψ) ^ m → s ∈ I.map ψ ^ m) :
    (φ.comp ψ).Flat := by sorry
