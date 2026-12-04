-- Prove2me | Theorems.hex_a4.hex_b6.Thm_GlobalTheory_WindowIso_isNil_kron
-- name    : GlobalTheory.WindowIso.isNil_kron
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:48:24.414486+00:00
-- url     : https://prove2.me/theorems/a4b6ff9e-62cb-53a8-8702-e6cd73ff04f3
-- title:
--   Window Iso: is Nil kron
-- statement:
--   The Window Iso construction uses the is Nil kron property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoWindowsOfMatrixCongrModTau.lean#L73-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoWindowsOfMatrixCongrModTau.lean#L73-L94

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_ef.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfFrobeniusSemilinearEquationExistsUniqueStatement
import Definitions.hex_e1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoWindowsOfMatrixCongrModTau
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

theorem GlobalTheory.WindowIso.isNil_kron {B O ι : Type} [CommRing B] [CommRing O] [IsLocalRing O] [Fintype ι] [DecidableEq ι]
    (θ : B →+* O) (σ : B →+* B) (M N : Matrix ι ι B) (h : IsNil θ σ M) : IsNil θ σ (kron M N) := by sorry
