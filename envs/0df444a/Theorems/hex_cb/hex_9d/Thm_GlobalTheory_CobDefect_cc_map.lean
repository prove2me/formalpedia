-- Prove2me | Theorems.hex_cb.hex_9d.Thm_GlobalTheory_CobDefect_cc_map
-- name    : GlobalTheory.CobDefect.cc_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:07:19.110381+00:00
-- url     : https://prove2.me/theorems/cb9d06c2-c232-5a03-881e-71af12b382a8
-- title:
--   Cob Defect: cc map
-- statement:
--   The Cob Defect construction uses the cc map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupLawCoboundaryOneSubstOfEndomorphism.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupLawCoboundaryOneSubstOfEndomorphism.lean#L16-L18

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_24.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomNmulOfIsLawStatement
import Definitions.hex_85.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryOneSubstOfEndomorphism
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
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobDefect

theorem GlobalTheory.CobDefect.cc_map {R S σ : Type} [CommRing R] [CommRing S] (φ : R →+* S) (f : MvPowerSeries σ R) :
    constantCoeff (map φ f) = φ (constantCoeff f) := by sorry
