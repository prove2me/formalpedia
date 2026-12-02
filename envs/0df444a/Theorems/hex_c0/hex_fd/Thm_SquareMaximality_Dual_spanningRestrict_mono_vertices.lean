-- Prove2me | Theorems.hex_c0.hex_fd.Thm_SquareMaximality_Dual_spanningRestrict_mono_vertices
-- name    : SquareMaximality.Dual.spanningRestrict_mono_vertices
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:11:36.541519+00:00
-- url     : https://prove2.me/theorems/c0fd50c2-d9ef-5047-a217-3087bdf22978
-- title:
--   Dual: spanning Restrict mono vertices
-- statement:
--   The Dual construction uses the spanning Restrict mono vertices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L197-L202
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L197-L202

import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators

theorem SquareMaximality.Dual.spanningRestrict_mono_vertices
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {S T : Finset V} (hST : S ⊆ T) :
    spanningRestrict G S ≤ spanningRestrict G T := by sorry
