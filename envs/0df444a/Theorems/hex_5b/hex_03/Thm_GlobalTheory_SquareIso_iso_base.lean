-- Prove2me | Theorems.hex_5b.hex_03.Thm_GlobalTheory_SquareIso_iso_base
-- name    : GlobalTheory.SquareIso.iso_base
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:32:54.191077+00:00
-- url     : https://prove2.me/theorems/5b03330a-b343-4e10-97ca-485f5e8f786e
-- title:
--   Square Iso: iso base
-- statement:
--   The Square Iso construction uses the iso base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSquareIsomorphism.lean#L92-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSquareIsomorphism.lean#L92-L100

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_08.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobalStatement
import Definitions.hex_d6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationLocalFactorSystemStatement
import Definitions.hex_33.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareIsomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SquareIso
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
variable {B U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)}
  {j₁ j₂ j₃ j₁' j₂' : Fl g → Pt E g → ℂ} {φ ψ : Pt E g → ℂ}

theorem GlobalTheory.SquareIso.iso_base {c : E → ℂ} (hc : DifferentiableOn ℂ c B) (hc0 : ∀ b ∈ B, c b ≠ 0)
    (h : IsBundleIso B τ M j₁ j₂ φ) : IsBundleIso B τ M j₁ j₂ (fun P => φ P * c P.1) := by sorry
