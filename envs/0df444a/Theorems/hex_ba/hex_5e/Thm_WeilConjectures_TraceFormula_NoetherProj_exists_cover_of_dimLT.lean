-- Prove2me | Theorems.hex_ba.hex_5e.Thm_WeilConjectures_TraceFormula_NoetherProj_exists_cover_of_dimLT
-- name    : WeilConjectures.TraceFormula.NoetherProj.exists_cover_of_dimLT
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:46:31.705832+00:00
-- url     : https://prove2.me/theorems/ba5e330c-5da0-540e-ad55-913f4561b008
-- title:
--   A closed set of dimension less than m is covered by m opens of a family meeting every finite set
-- statement:
--   Let $X$ be a noetherian topological space and $(U_t)$ a family of open sets such that every finite subset of $X$ lies in some $U_t$. Then for every $m$ and every closed $Z$ with `DimLT Z m`, there are $t_0,\dots,t_{m-1}$ with $Z\subset U_{t_0}\cup\dots\cup U_{t_{m-1}}$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7e.hex_21.Def_WeilConjectures_TraceFormula_ChainDimensionBoundComplement

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.NoetherProj
open TopologicalSpace Order
variable {X : Type*} [TopologicalSpace X]

theorem WeilConjectures.TraceFormula.NoetherProj.exists_cover_of_dimLT [NoetherianSpace X] {ι : Type*} (U : ι → Set X)
    (hU : ∀ t, IsOpen (U t)) (hfin : ∀ P : Set X, P.Finite → ∃ t, P ⊆ U t) :
    ∀ (m : ℕ) (Z : Set X), IsClosed Z → DimLT Z m → ∃ ts : Fin m → ι, Z ⊆ ⋃ k, U (ts k) := by sorry
