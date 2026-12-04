-- Prove2me | Theorems.hex_d0.hex_8e.Thm_GlobalTheory_Katz_map_coboundaryOne_teichmullerLift_law
-- name    : GlobalTheory.Katz.map_coboundaryOne_teichmullerLift_law
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:38:01.353593+00:00
-- url     : https://prove2.me/theorems/d08e48a0-391c-548e-866e-ad5d798b0eed
-- title:
--   Katz: map coboundary One teichmuller Lift law
-- statement:
--   The Katz construction uses the map coboundary One teichmuller Lift law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapFormalGroupLawQuasiLogarithms.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapFormalGroupLawQuasiLogarithms.lean#L26-L33

import Mathlib
import Definitions.hex_c0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstLiftXPowFrob
import Definitions.hex_5a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapFormalGroupLawQuasiLogarithms
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.Katz
variable (p : ℕ) [Fact p.Prime] {k k' : Type} [Field k] [CharP k p] [Field k'] [CharP k' p]

theorem GlobalTheory.Katz.map_coboundaryOne_teichmullerLift_law (σ : k →+* k') {d : ℕ} (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k)
    (hμ : ∀ i, constantCoeff (μ i) = 0) (f : MvPowerSeries (Fin d) (Fr p k)) :
    MvPowerSeries.map (frMap p σ) (cob1 (fun i => lift p (μ i)) f) =
      cob1 (fun i => lift p (MvPowerSeries.map σ (μ i))) (MvPowerSeries.map (frMap p σ) f) := by sorry
