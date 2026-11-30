-- Prove2me | Theorems.hex_7f.hex_79.Thm_GlobalTheory_EtC_unit_eq_zero_dvd
-- name    : GlobalTheory.EtC.unit_eq_zero_dvd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T22:37:10.361523+00:00
-- url     : https://prove2.me/theorems/7f79f40c-5110-5d5b-9dc5-7fb506ce7118
-- title:
--   Et C: unit eq zero dvd
-- statement:
--   The Et C construction uses the unit eq zero dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSheafExtendScalarsZmodKernelLocallyMultiple.lean#L11-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSheafExtendScalarsZmodKernelLocallyMultiple.lean#L11-L48

import Mathlib
import Definitions.hex_90.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendScalarsUliftHomAdditive
import Definitions.hex_21.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLiftStatement
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_fe.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafExtendScalarsZmodKernelLocallyMultiple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
open ChangeOfRings

theorem GlobalTheory.EtC.unit_eq_zero_dvd {Q q : ℕ} [NeZero Q] (hq : q ∣ Q) (N : ModuleCat.{1} (ULift.{1} (ZMod Q))) (y : N)
    (h : ((ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} (uliftHom (ZMod.castHom hq (ZMod q)))).unit.app N).hom y = 0) :
    ∃ z : N, y = q • z := by sorry
