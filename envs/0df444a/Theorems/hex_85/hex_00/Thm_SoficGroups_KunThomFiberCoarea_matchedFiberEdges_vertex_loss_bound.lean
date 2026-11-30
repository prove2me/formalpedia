-- Prove2me | Theorems.hex_85.hex_00.Thm_SoficGroups_KunThomFiberCoarea_matchedFiberEdges_vertex_loss_bound
-- name    : SoficGroups.KunThomFiberCoarea.matchedFiberEdges_vertex_loss_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:24.345557+00:00
-- url     : https://prove2.me/theorems/85001898-4a00-4062-8859-6ab8cda259f0
-- title:
--   SoficGroups.KunThomFiberCoarea.matchedFiberEdges_vertex_loss_bound
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open SoficGroups.KunThomFiberCoarea

theorem SoficGroups.KunThomFiberCoarea.matchedFiberEdges_vertex_loss_bound
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (U : Finset (V × V))
    (h : ℝ) (hpositive : 0 < h)
    (hexp : ∀ A : Finset V,
      h * min (A.card : ℝ)
        ((Fintype.card V : ℝ) - A.card) ≤
          (SoficGroups.boundary σ A : ℝ))
    (hfirst : Fintype.card V ≤
      2 * (singletonSupport (firstMultiplicity U)).card)
    (hsecond : Fintype.card V ≤
      2 * (singletonSupport (secondMultiplicity U)).card) :
    h * ((Fintype.card V - (matchedFiberEdges U).card : ℕ) : ℝ) ≤
      4 * (SoficGroups.boundary
        (fun i => (σ i).prodCongr (σ i)) U : ℝ) := by sorry
