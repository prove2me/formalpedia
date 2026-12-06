-- Prove2me | Theorems.hex_98.hex_3b.Thm_WeilConjectures_TraceFormula_Model_Cx_Hmap_eq_of_htp
-- name    : WeilConjectures.TraceFormula.Model.Cx.Hmap_eq_of_htp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:56.299673+00:00
-- url     : https://prove2.me/theorems/983b4948-5220-5c5a-a441-5581f156a395
-- title:
--   Homotopic chain maps induce the same map on homology
-- statement:
--   For concrete complexes of modules, homotopic chain maps induce equal maps on homology.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Model
open Cx
universe u u' u'' v v' v''
variable {R : Type u} [CommRing R] {S : Type u'} [CommRing S] {T : Type u''} [CommRing T]
  {σ : R →+* S} {τ : S →+* T} {κ : R →+* T} [RingHomCompTriple σ τ κ]
  {C : Cx.{u, v} R} {D : Cx.{u', v'} S} {E : Cx.{u'', v''} T}
variable {f g : ∀ i, C.X i →ₛₗ[σ] D.X i}

theorem WeilConjectures.TraceFormula.Model.Cx.Hmap_eq_of_htp (hf : IsChain C D f) (hg : IsChain C D g) (h : Htp C D f g) (i : ℕ)
    (x : C.H i) : Hmap hg i x = Hmap hf i x := by sorry
