-- Prove2me | Theorems.hex_91.hex_d4.Thm_GroundTheory_Automorphic_ArchWhittaker_isWhit_of_mem
-- name    : GroundTheory.Automorphic.ArchWhittaker.isWhit_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:49:29.675135+00:00
-- url     : https://prove2.me/theorems/91d4becc-dcbc-5d65-853a-ff9d7787ee77
-- title:
--   Arch Whittaker: is Whit of mem
-- statement:
--   The Arch Whittaker construction uses the is Whit of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Uniqueness.lean#L215-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Uniqueness.lean#L215-L219

import Mathlib
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Definitions.hex_ca.hex_38.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Uniqueness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}

theorem GroundTheory.Automorphic.ArchWhittaker.isWhit_of_mem {ψ : ℝ → ℂ} {l : hGL2.SmoothFrechet (πσ σ) →L[ℂ] ℂ}
    (hl : l ∈ whitSpace σ ψ) : IsWhit σ ψ (toLin l) := by sorry
