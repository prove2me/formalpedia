-- Prove2me | Theorems.hex_8d.hex_a5.Thm_CityIndiff_until_bad
-- name    : CityIndiff.until_bad
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:50.826104+00:00
-- url     : https://prove2.me/theorems/8da52eea-cb8a-5415-b0f0-f582147bb512
-- title:
--   Identical until bad
-- statement:
--   Let $\Omega$ be a finite type with the uniform distribution and $E_1,E_2,\mathrm{Bad}$ events on $\Omega$. If $E_1(\omega)\iff E_2(\omega)$ for every $\omega$ outside $\mathrm{Bad}$, then $|\Pr[E_1]-\Pr[E_2]|\le\Pr[\mathrm{Bad}]$.
-- source:
--   M. Bellare, P. Rogaway, The security of triple encryption and a framework for code-based game-playing proofs, EUROCRYPT 2006, https://eprint.iacr.org/2004/331 (fundamental lemma of game playing)

import Mathlib
import Definitions.hex_36.hex_bf.Def_CityIndiff

open CityIndiff

/-- **Identical until bad (fundamental lemma of game playing).** On a finite uniform
probability space, if two events agree outside a bad event, their probabilities differ by
at most the probability of the bad event. -/
theorem CityIndiff.until_bad {Ω : Type} [Fintype Ω] (E₁ E₂ Bad : Ω → Prop)
    (h : ∀ ω, ¬ Bad ω → (E₁ ω ↔ E₂ ω)) :
    |prob E₁ - prob E₂| ≤ prob Bad := by sorry
