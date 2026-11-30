-- Prove2me | Theorems.hex_a7.hex_f7.Thm_UpperTheory_V_Lit_Dr_Geo_incl_apply
-- name    : UpperTheory.V.Lit.Dr.Geo.incl_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:28:46.653053+00:00
-- url     : https://prove2.me/theorems/a7f76c3b-19dd-549e-8737-25cd9d8e4913
-- title:
--   Geo: incl apply
-- statement:
--   The Geo construction uses the incl apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/DifferentiableAtOm.lean#L140-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/DifferentiableAtOm.lean#L140-L141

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

theorem UpperTheory.V.Lit.Dr.Geo.incl_apply (f : S → Fin d → ℂ) (s : S) {p : V} (hp : p ∈ G.Y) (v : Fin 0 → V) : (G.incl f).1 s p v = f s := by sorry
