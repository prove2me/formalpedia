-- Prove2me | Theorems.hex_a9.hex_fa.Thm_GlobalTheory_Katz_constantCoeff_powerSeriesEvalTwoGroups_zero_of
-- name    : GlobalTheory.Katz.constantCoeff_powerSeriesEvalTwoGroups_zero_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:37:59.696675+00:00
-- url     : https://prove2.me/theorems/a9facd8a-939a-506a-b202-3fa93511ece8
-- title:
--   Katz: constant Coeff power Series Eval Two Groups zero of
-- statement:
--   The Katz construction uses the constant Coeff power Series Eval Two Groups zero of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCommFormalGroupLawMap.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCommFormalGroupLawMap.lean#L22-L27

import Mathlib
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_fa.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCommFormalGroupLawMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.Katz
variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {d : ℕ} {τ : Type}

theorem GlobalTheory.Katz.constantCoeff_powerSeriesEvalTwoGroups_zero_of {c : MvPowerSeries (Fin d ⊕ Fin d) R}
    (hc : constantCoeff c = 0) {u v : Fin d → MvPowerSeries τ R}
    (hu : ∀ i, constantCoeff (u i) = 0) (hv : ∀ i, constantCoeff (v i) = 0) :
    constantCoeff (at2 c u v) = 0 := by sorry
