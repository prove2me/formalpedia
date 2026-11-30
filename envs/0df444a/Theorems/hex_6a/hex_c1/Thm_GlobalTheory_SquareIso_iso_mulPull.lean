-- Prove2me | Theorems.hex_6a.hex_c1.Thm_GlobalTheory_SquareIso_iso_mulPull
-- name    : GlobalTheory.SquareIso.iso_mulPull
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:31:45.673614+00:00
-- url     : https://prove2.me/theorems/6ac16f48-3356-5e3b-a491-e98c5c037e89
-- title:
--   Square Iso: iso mul Pull
-- statement:
--   The Square Iso construction uses the iso mul Pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSquareIsomorphism.lean#L102-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSquareIsomorphism.lean#L102-L109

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

theorem GlobalTheory.SquareIso.iso_mulPull (n : ℤ) (h : IsBundleIso B τ (stdLat g) j₁ j₂ φ) :
    IsBundleIso B τ (stdLat g) (mulPullFactor n j₁) (mulPullFactor n j₂)
      (fun P => φ (mulN n P)) := by sorry
