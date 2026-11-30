-- Prove2me | Theorems.hex_49.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Vert_mem_of_denominators
-- name    : GlobalTheory.CompanionTheory.Ar.Vert.mem_of_denominators
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:54:54.171015+00:00
-- url     : https://prove2.me/theorems/49f2ea1b-7432-5dba-9769-47b98786fb3b
-- title:
--   Vert: mem of denominators
-- statement:
--   The Vert construction uses the mem of denominators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsVerticalBound.lean#L36-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsVerticalBound.lean#L36-L57

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsVerticalBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Vert
variable {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Vert.mem_of_denominators (A : Subring Ω) (t : Ω)
    (H : ∀ M : Ideal A, M.IsMaximal → ∃ b : A, b ∉ M ∧ (b : Ω) * t ∈ A) : t ∈ A := by sorry
