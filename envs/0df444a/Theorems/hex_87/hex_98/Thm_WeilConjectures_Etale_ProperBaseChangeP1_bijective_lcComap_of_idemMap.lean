-- Prove2me | Theorems.hex_87.hex_98.Thm_WeilConjectures_Etale_ProperBaseChangeP1_bijective_lcComap_of_idemMap
-- name    : WeilConjectures.Etale.ProperBaseChangeP1.bijective_lcComap_of_idemMap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:13:10.486283+00:00
-- url     : https://prove2.me/theorems/8798cc27-7c84-5903-ab1b-6d26f53cb156
-- title:
--   Locally constant functions are determined by idempotents of global functions
-- statement:
--   Let $g:S\to T$ be a morphism of schemes with $S$ quasi-compact. If $g$ induces a bijection between idempotents of $\Gamma(T,\mathcal O)$ and of $\Gamma(S,\mathcal O)$, then pullback of locally constant $M$-valued functions along $g$ is bijective for every type $M$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2f.hex_da.Def_WeilConjectures_Etale_ProperBaseChangeP1Idempotents

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.ProperBaseChangeP1
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
universe u v

theorem WeilConjectures.Etale.ProperBaseChangeP1.bijective_lcComap_of_idemMap {S T : Scheme.{u}} [CompactSpace S] (g : S ⟶ T)
    (hg : Function.Bijective (idemMap g.appTop)) (M : Type v) :
    Function.Bijective (HenselPair.lcComap M g) := by sorry
