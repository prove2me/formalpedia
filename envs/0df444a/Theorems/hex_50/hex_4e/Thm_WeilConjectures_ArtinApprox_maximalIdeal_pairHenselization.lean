-- Prove2me | Theorems.hex_50.hex_4e.Thm_WeilConjectures_ArtinApprox_maximalIdeal_pairHenselization
-- name    : WeilConjectures.ArtinApprox.maximalIdeal_pairHenselization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:23.631181+00:00
-- url     : https://prove2.me/theorems/504e3496-938b-596e-a7f4-248153e3d150
-- title:
--   The maximal ideal of the henselization along a maximal ideal
-- statement:
--   If $I$ is a maximal ideal of $A$ and $A^h$ the henselization of $(A,I)$, then the maximal ideal of $A^h$ is $IA^h$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.2 (tag 0AGU), p. 36. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_67.hex_11.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy2
import Mathlib

open WeilConjectures
open WeilConjectures.ArtinApprox
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits IsLocalRing
open WeilConjectures.Etale WeilConjectures.Etale WeilConjectures.Etale.Henselization
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

theorem WeilConjectures.ArtinApprox.maximalIdeal_pairHenselization [I.IsMaximal] :
    maximalIdeal (pairHenselization I) = I.map (algebraMap A (pairHenselization I)) := by sorry
