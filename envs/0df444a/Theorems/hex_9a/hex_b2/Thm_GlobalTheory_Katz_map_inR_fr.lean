-- Prove2me | Theorems.hex_9a.hex_b2.Thm_GlobalTheory_Katz_map_inR_fr
-- name    : GlobalTheory.Katz.map_inR_fr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:37:59.752792+00:00
-- url     : https://prove2.me/theorems/9ab2b519-8bc9-515a-a8b8-dc1bd0999b0c
-- title:
--   Katz: map in R fr
-- statement:
--   The Katz construction uses the map in R fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapFormalGroupLawQuasiLogarithms.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapFormalGroupLawQuasiLogarithms.lean#L20-L24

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

theorem GlobalTheory.Katz.map_inR_fr {R S : Type} [CommRing R] [CommRing S] (h : R →+* S) {d : ℕ}
    (f : MvPowerSeries (Fin d) R) : MvPowerSeries.map h (inR f) = inR (MvPowerSeries.map h f) := by sorry
