-- Prove2me | Theorems.hex_64.hex_5d.Thm_GlobalTheory_WindowIso_kron_mulVec
-- name    : GlobalTheory.WindowIso.kron_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:16:03.056296+00:00
-- url     : https://prove2.me/theorems/645d18b0-f0f6-5c4f-a9f7-247581910fdd
-- title:
--   Window Iso: kron mul Vec
-- statement:
--   The Window Iso construction uses the kron mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoWindowsOfMatrixCongrModTau.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoWindowsOfMatrixCongrModTau.lean#L44-L50

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_ef.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfFrobeniusSemilinearEquationExistsUniqueStatement
import Definitions.hex_e1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoWindowsOfMatrixCongrModTau
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.WindowIso
variable {B : Type} [CommRing B] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.WindowIso.kron_mulVec (σ : B →+* B) (M N Y : Matrix ι ι B) (x : ι × ι) :
    (kron M N).mulVec (fun y => σ (Y y.1 y.2)) x = (M * Y.map σ * N) x.1 x.2 := by sorry
