-- Prove2me | Theorems.hex_83.hex_d0.Thm_CrystallineSemistableComparison_exists_tilt_section
-- name    : CrystallineSemistableComparison.exists_tilt_section
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:28:22.451343+00:00
-- url     : https://prove2.me/theorems/83d099e9-4998-40ae-8e75-246a5dc3f5e4
-- title:
--   Crystalline Semistable Comparison: exists tilt section
-- statement:
--   The Crystalline Semistable Comparison construction uses the exists tilt section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TiltSectionUnits/ResAbs.lean#L23-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TiltSectionUnits/ResAbs.lean#L23-L51

import Mathlib
import Definitions.hex_09.hex_5b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TiltSectionUnits_ResAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open CrystallineSemistableComparison
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
  {R : Type*} [CommRing R] [IsLocalRing R] [CharP (IsLocalRing.ResidueField R) p]
  [PerfectRing (IsLocalRing.ResidueField R) p]

theorem CrystallineSemistableComparison.exists_tilt_section (f : R →+* O) (n : ℕ)
    (hn : ∀ y ∈ IsLocalRing.maximalIdeal R, f y ^ p ^ n ∈ span {(p : O)}) :
    ∃ s : IsLocalRing.ResidueField R →+* PreTilt O p, ∀ x : R, ∃ (a : O) (m : R),
      m ∈ IsLocalRing.maximalIdeal R ∧ (s (IsLocalRing.residue R x)).untilt - f x = p * a + f m := by sorry
