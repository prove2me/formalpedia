-- Prove2me | Theorems.hex_d5.hex_98.Thm_WeilConjectures_Etale_nonempty_algEquiv_pairHenselization
-- name    : WeilConjectures.Etale.nonempty_algEquiv_pairHenselization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:31.446159+00:00
-- url     : https://prove2.me/theorems/d5983694-b23b-55d3-8f01-871204a7cbd1
-- title:
--   Henselization along a maximal ideal and a power of it
-- statement:
--   Let $J_1\subseteq J_2$ be ideals of $P$ with $J_2$ maximal and $J_2^k\subseteq J_1$. The henselizations of $(P,J_1)$ and $(P,J_2)$ are isomorphic as $P$-algebras.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.6 (tag 0F0L), p. 37. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open Polynomial IsLocalRing WeilConjectures.Etale WeilConjectures.Etale.Henselization
universe u

theorem WeilConjectures.Etale.nonempty_algEquiv_pairHenselization {P : Type u} [CommRing P] (J₁ J₂ : Ideal P)
    [J₂.IsMaximal] (h12 : J₁ ≤ J₂) (k : ℕ) (hk : J₂ ^ k ≤ J₁) :
    Nonempty (pairHenselization J₁ ≃ₐ[P] pairHenselization J₂) := by sorry
