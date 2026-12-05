-- Prove2me | Theorems.hex_56.hex_79.Thm_WeilConjectures_Etale_genTransition_open_counit
-- name    : WeilConjectures.Etale.genTransition_open_counit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T12:11:54.959604+00:00
-- url     : https://prove2.me/theorems/5679ef56-ecb0-5430-80e2-e781639f2e0c
-- title:
--   The open counit read through extension by zero is the transition
-- statement:
--   For open immersions $\iota:W\to U$, $b:W'\to W$, the open counit $\kappa_b$ on the levels, read through $\iota_!$ and the composition isomorphism, is the transition $(b\iota)_!\Lambda_\nu\to\iota_!\Lambda_\nu$ (`genTransition ι b`).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.11, p. 268. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5b.hex_38.Def_WeilConjectures_Etale_OpenCounitConst

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

theorem WeilConjectures.Etale.genTransition_open_counit (ℓ : ℕ) [Fact ℓ.Prime] {W W' U : Scheme.{0}} (ι : W ⟶ U) [IsOpenImmersion ι]
    (b : W' ⟶ W) [IsOpenImmersion b] :
    (∀ A : Ab.{1}, etaleAug b A = (openCounitConst b).app A) ∧
    (∀ A : Ab.{1}, genTransition ι b A =
      (shriekCompIso b ι).hom.app (const W' A) ≫ (shriek ι).map ((openCounitConst b).app A)) ∧
    (∀ ν : ℕ, genTransition ι b (Lam.{0} ℓ ν) =
      (shriekCompIso b ι).hom.app (const W' (Lam.{0} ℓ ν)) ≫
        (shriek ι).map ((higherDirectImageZeroIso (𝟙 W) ≪≫ smallEtalePushforwardId W).inv.app
            ((shriek b).obj (const W' (Lam.{0} ℓ ν))) ≫ (openCounitLevels ℓ b).app ν)) := by sorry
