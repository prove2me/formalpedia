-- Prove2me | Theorems.hex_5c.hex_ba.Thm_SoficGroups_KunThomInvariantOrthogonal_orthogonalRepresentation_no_fixed
-- name    : SoficGroups.KunThomInvariantOrthogonal.orthogonalRepresentation_no_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:25.142856+00:00
-- url     : https://prove2.me/theorems/5cbafd3e-91c4-4702-b05e-679fa2de5cec
-- title:
--   SoficGroups.KunThomInvariantOrthogonal.orthogonalRepresentation_no_fixed
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open SoficGroups.KunThomInvariantOrthogonal
open Filter Topology
open scoped ComplexConjugate Pointwise
universe u v
variable {G : Type u} {H : Type v} [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem SoficGroups.KunThomInvariantOrthogonal.orthogonalRepresentation_no_fixed
    (π : SoficGroups.UnitaryRepresentation G H)
    (x : (invariantSubmodule π)ᗮ)
    (hx : ∀ g : G, orthogonalRepresentation π g x = x) :
    x = 0 := by sorry
