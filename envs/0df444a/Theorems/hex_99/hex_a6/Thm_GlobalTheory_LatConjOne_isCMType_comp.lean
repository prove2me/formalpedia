-- Prove2me | Theorems.hex_99.hex_a6.Thm_GlobalTheory_LatConjOne_isCMType_comp
-- name    : GlobalTheory.LatConjOne.isCMType_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:42:42.323845+00:00
-- url     : https://prove2.me/theorems/99a65bd3-3ccf-5fdd-878a-0175724bd0a9
-- title:
--   Lat Conj One: is CMType comp
-- statement:
--   The Lat Conj One construction uses the is CMType comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordInEqOfJet.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordInEqOfJet.lean#L50-L55

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_71.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordInEqOfJet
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
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum iterD cWt risingFactor DerivFormula)
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (IsConjWt upIdele IsLatOf)
open GlobalTheory.ToricTransport (coordIn)
open scoped Classical
open GlobalTheory GlobalTheory.LatConjOne

theorem GlobalTheory.LatConjOne.isCMType_comp {E : Type} [Field E] [NumberField E] {I : Type} {φ : I → E →+* ℂ} (hφ : IsCMType φ) (π : I ≃ I) :
    IsCMType (fun i => φ (π i)) := by sorry
