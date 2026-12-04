-- Prove2me | Theorems.hex_5b.hex_eb.Thm_GlobalTheory_MapLaw_mvPowerSeriesMap_evalTwoGroups
-- name    : GlobalTheory.MapLaw.mvPowerSeriesMap_evalTwoGroups
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:24:11.918475+00:00
-- url     : https://prove2.me/theorems/5beb8b38-7ab0-51de-9518-72bbe7a47f5a
-- title:
--   Map Law: mv Power Series Map eval Two Groups
-- statement:
--   The Map Law construction uses the mv Power Series Map eval Two Groups property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCommFormalGroupLawMapNatMultiple.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCommFormalGroupLawMapNatMultiple.lean#L30-L38

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_92.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCommFormalGroupLawMapNatMultiple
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
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.MapLaw
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ} {τ : Type}

theorem GlobalTheory.MapLaw.mvPowerSeriesMap_evalTwoGroups (r : R →+* S) (c : MvPowerSeries (Fin d ⊕ Fin d) R)
    {u v : Fin d → MvPowerSeries τ R} (hu : ∀ i, constantCoeff (u i) = 0)
    (hv : ∀ i, constantCoeff (v i) = 0) :
    map r (at2 c u v) = at2 (map r c) (fun i => map r (u i)) (fun i => map r (v i)) := by sorry
