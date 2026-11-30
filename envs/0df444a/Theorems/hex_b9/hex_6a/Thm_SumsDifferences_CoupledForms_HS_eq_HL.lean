-- Prove2me | Theorems.hex_b9.hex_6a.Thm_SumsDifferences_CoupledForms_HS_eq_HL
-- name    : SumsDifferences.CoupledForms.HS_eq_HL
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:37:47.9938+00:00
-- url     : https://prove2.me/theorems/b96aef5c-8ebb-4c0c-9ceb-7f3727b1d3f7
-- title:
--   Coupled Forms: HS eq HL
-- statement:
--   `HS` of the forms `cv 0, …, cv 4` on a subfamily listed by `Ls` equals `HL` of those forms.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L379-L393
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L379-L393

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem SumsDifferences.CoupledForms.HS_eq_HL (Γ : Finset (G × G)) (cv : Fin 5 → V4) (Ls : List (Fin 5)) :
    HS (Γ ×ˢ Γ) (pw Γ) (fun j q => form (cv j) q) Ls.toFinset = HL Γ (Ls.map cv) := by sorry
