-- Prove2me | Theorems.hex_b0.hex_b2.Thm_WeilConjectures_Etale_pullbackH_eq_zero_of_free_comp_eq_zero
-- name    : WeilConjectures.Etale.pullbackH_eq_zero_of_free_comp_eq_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:07:00.483164+00:00
-- url     : https://prove2.me/theorems/b0b265c7-8af8-583d-9d90-cbf535ee4f0b
-- title:
--   Restriction of a class killed by the free sheaf map
-- statement:
--   Let $W$ be étale over $B$ and $e\in H^q(B,\Lambda)$. If $e$ composed with $\mathbb Z[W]\to\mathbb Z_B$ is $0$ in $\operatorname{Ext}^q(\mathbb Z[W],\Lambda)$, then the pullback of $e$ to $W$ is $0$.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 7.1 (tag 03F3), p. 7. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_59.hex_ed.Def_WeilConjectures_Etale_FreeTerminal
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
universe u

theorem WeilConjectures.Etale.pullbackH_eq_zero_of_free_comp_eq_zero {B : Scheme.{u}} (W : B.Etale) (Λ : Ab.{u + 1})
    (q : ℕ) (e : SmallEtaleCohomology B (const B Λ) q)
    (h : (Ext.mk₀ ((freeSheafFunctor (smallEtaleSiteTopology B)).map
        ((termIsTerminal B).from W))).comp
      ((Ext.mk₀ (freeSheafTerminalIso (smallEtaleSiteTopology B) (termIsTerminal B)).hom).comp
        e (zero_add q)) (zero_add q) = 0) :
    pullbackH W.hom Λ q e = 0 := by sorry
