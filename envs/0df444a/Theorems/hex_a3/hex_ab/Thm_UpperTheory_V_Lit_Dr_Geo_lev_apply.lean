-- Prove2me | Theorems.hex_a3.hex_ab.Thm_UpperTheory_V_Lit_Dr_Geo_lev_apply
-- name    : UpperTheory.V.Lit.Dr.Geo.lev_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:28:50.763051+00:00
-- url     : https://prove2.me/theorems/a3ab1e86-72b7-58bd-a147-a2808e2e0889
-- title:
--   Geo: lev apply
-- statement:
--   The Geo construction uses the lev apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/DifferentiableAtOm.lean#L73-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/DifferentiableAtOm.lean#L73-L73

import Mathlib
import Definitions.hex_e5.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_DifferentiableAtOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Dr
open UpperTheory.V.Lit.Dr.Geo
variable {Γ V S : Type} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ} (G : Geo Γ V S d)

theorem UpperTheory.V.Lit.Dr.Geo.lev_apply (γ : Γ) (f : S → Fin d → ℂ) (s : S) : G.lev γ f s = G.ξ γ *ᵥ f (G.σ γ⁻¹ s) := by sorry
