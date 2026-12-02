-- Prove2me | Theorems.hex_b1.hex_2e.Thm_DeGiorgi_ae_on_set_of_ae_on_finite_cover
-- name    : DeGiorgi.ae_on_set_of_ae_on_finite_cover
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:29:18.910477+00:00
-- url     : https://prove2.me/theorems/b12e357e-45f5-5660-970f-6c827035f0cd
-- title:
--   De Giorgi: ae on set of ae on finite cover
-- statement:
--   An a.e. statement on each member of a finite cover yields an a.e. statement
--   on the covered set.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/FiniteCover.lean#L292-L302
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/FiniteCover.lean#L292-L302

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_22.hex_ce.Def_DeGiorgi_FiniteCover
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open DeGiorgi

theorem DeGiorgi.ae_on_set_of_ae_on_finite_cover
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} {t : Finset ι}
    {s : Set α} {U : ι → Set α} {P : α → Prop}
    (hcover : s ⊆ ⋃ i ∈ t, U i)
    (hlocal : ∀ i ∈ t, ∀ᵐ x ∂ μ.restrict (U i), P x) :
    ∀ᵐ x ∂ μ.restrict s, P x := by sorry
