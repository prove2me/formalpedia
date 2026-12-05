-- Prove2me | Theorems.hex_6c.hex_ca.Thm_WeilConjectures_Etale_tHensLocalization_primes_over_uniformizer
-- name    : WeilConjectures.Etale.tHensLocalization_primes_over_uniformizer
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:29.928451+00:00
-- url     : https://prove2.me/theorems/6ccaa313-a439-500e-99cf-7b86e1e61c91
-- title:
--   Primes over the uniformizer in $A\{t\}$ localized at a height one prime
-- statement:
--   For a ring $A$ and an ideal $I$, $A\{t\}$ (Lean `THens A I`) denotes the henselization of the pair $(A[t],I[t]+(t))$, with $A\to A\{t\}$ (`tBase`). Let $A$ be a noetherian henselian local ring, $\mathfrak p$ a prime with $\pi\in\mathfrak p$ generating $\mathfrak pA_{\mathfrak p}$, and $C$ the localization of $A\{t\}$ at the image of $A\setminus\mathfrak p$. Then $(\pi)$ is a non-maximal prime of $C$, and every other prime $\mathfrak P\ni\pi$ of $C$ is maximal and generated, up to elements outside $\mathfrak P$, by $\pi$ and one element $\gamma$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemmas 46.12 (tag 0AH1) and 46.13 (tag 07QQ), p. 116. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, proof of Theorem 7.7, p. 77 (PDF p. 93). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing
open WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.tHensLocalization_primes_over_uniformizer (A : Type) [CommRing A] [IsNoetherianRing A]
    [HenselianLocalRing A] (p : Ideal A) [p.IsPrime] (π : A) (hπp : π ∈ p)
    (hπ : ∀ a ∈ p, ∃ s, s ∉ p ∧ s * a ∈ Ideal.span {π})
    (C : Type) [CommRing C] [Algebra (THens A (maximalIdeal A)) C]
    [hloc : IsLocalization (p.primeCompl.map (tBase A (maximalIdeal A))) C] :
    (Ideal.span {algebraMap (THens A (maximalIdeal A)) C (tBase A (maximalIdeal A) π)}).IsPrime ∧
    ¬ (Ideal.span {algebraMap (THens A (maximalIdeal A)) C
      (tBase A (maximalIdeal A) π)}).IsMaximal ∧
    ∀ 𝔓 : Ideal C, 𝔓.IsPrime →
      algebraMap (THens A (maximalIdeal A)) C (tBase A (maximalIdeal A) π) ∈ 𝔓 →
      𝔓 ≠ Ideal.span {algebraMap (THens A (maximalIdeal A)) C (tBase A (maximalIdeal A) π)} →
      𝔓.IsMaximal ∧ ∃ γ ∈ 𝔓, ∀ y ∈ 𝔓, ∃ u, u ∉ 𝔓 ∧ u * y ∈
        Ideal.span {algebraMap (THens A (maximalIdeal A)) C (tBase A (maximalIdeal A) π), γ} := by sorry
