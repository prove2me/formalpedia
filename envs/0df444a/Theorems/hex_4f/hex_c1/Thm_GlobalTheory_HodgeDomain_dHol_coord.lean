-- Prove2me | Theorems.hex_4f.hex_c1.Thm_GlobalTheory_HodgeDomain_dHol_coord
-- name    : GlobalTheory.HodgeDomain.dHol_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:38:29.952275+00:00
-- url     : https://prove2.me/theorems/4fc1a1c2-c3f1-561d-8892-2914f79fc864
-- title:
--   Hodge Domain: d Hol coord
-- statement:
--   The Hodge Domain construction uses the d Hol coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CurvNormNonneg.lean#L246-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CurvNormNonneg.lean#L246-L260

import Mathlib
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_8c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HPInvEqForm
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CurvNormNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.HodgeDomain
variable {ι : Type} [Fintype ι] {p q : ℕ}
variable {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.HodgeDomain.dHol_coord (τ : ι) (a : Fin p) (b : Fin q) (z ξ : Pt ι p q) :
    dHol (fun w => w τ a b) z ξ = ξ τ a b ∧ dAnti (fun w => w τ a b) z ξ = 0 := by sorry
