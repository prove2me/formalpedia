-- Prove2me | Theorems.hex_70.hex_fa.Thm_P2M_GlobalTheory_WindowIso_____d3fd8f096863
-- name    : P2M_GlobalTheory_WindowIso_____d3fd8f096863
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:48:29.133186+00:00
-- url     : https://prove2.me/theorems/70fa40d5-9e86-54f0-a432-3543cdb62963
-- title:
--   P2 M Global Theory Window Iso     d3fd8f096863: P2 M Global Theory Window Iso     d3fd8f096863
-- statement:
--   The P2 M Global Theory Window Iso     d3fd8f096863 construction uses the P2 M Global Theory Window Iso     d3fd8f096863 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoWindowsOfMatrixCongrModTau.lean#L157-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoWindowsOfMatrixCongrModTau.lean#L157-L163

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
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {ε : PreTilt O p} (F : BFrame ε)

theorem P2M_GlobalTheory_WindowIso_____d3fd8f096863 (hε : IsPrimitiveSystem ε) : F.θ F.τ = 0 := by sorry

alias «GlobalTheory».«WindowIso».«θ_τ» := P2M_GlobalTheory_WindowIso_____d3fd8f096863
