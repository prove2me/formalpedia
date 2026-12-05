-- Prove2me | Theorems.hex_9e.hex_c7.Thm_WeilConjectures_TraceFormula_Finiteness_exists_isClopen_isConnected
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_isClopen_isConnected
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:33:11.100161+00:00
-- url     : https://prove2.me/theorems/9ec741ae-cb39-5a1e-89da-399eb5b15cdc
-- title:
--   A nonempty noetherian topological space has a connected clopen subset
-- statement:
--   Every nonempty noetherian topological space contains a subset that is both open and closed and connected (a connected component, which is clopen since a noetherian space has finitely many components).
-- source:
--   Auxiliary lemma of this formalization (standard topology, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
set_option backward.isDefEq.respectTransparency.types false
universe u

theorem WeilConjectures.TraceFormula.Finiteness.exists_isClopen_isConnected {α : Type*} [TopologicalSpace α] [NoetherianSpace α]
    [Nonempty α] : ∃ Z : Set α, IsClopen Z ∧ IsConnected Z := by sorry
