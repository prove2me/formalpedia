-- Prove2me | Theorems.hex_a8.hex_5b.Thm_GlobalTheory_PerfdLat_b_eq_unit_smul_alDual
-- name    : GlobalTheory.PerfdLat.b_eq_unit_smul_alDual
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:54:25.413947+00:00
-- url     : https://prove2.me/theorems/a85b3e33-917d-5b4d-85b4-89811004d6bc
-- title:
--   Perfd Lat: b eq unit smul al Dual
-- statement:
--   The Perfd Lat construction uses the b eq unit smul al Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfCompEqSmul.lean#L129-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfCompEqSmul.lean#L129-L158

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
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
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat
open HodgeTateBal

theorem GlobalTheory.PerfdLat.b_eq_unit_smul_alDual : ∀ (p : ℕ) [Fact p.Prime] (D : PrismData p) (S : CycPerfd p), ∃ u : (S.R)ˣ,
    ∀ (G : PDivGroup p S.R) (c : ConstTate (eps S) G),
      (∀ m, b D c m = (u : S.R) • c.alDual (D.toLie G m)) ∧ Function.Injective c.alDual := by sorry
