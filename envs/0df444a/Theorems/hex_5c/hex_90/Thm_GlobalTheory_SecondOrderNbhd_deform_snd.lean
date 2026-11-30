-- Prove2me | Theorems.hex_5c.hex_90.Thm_GlobalTheory_SecondOrderNbhd_deform_snd
-- name    : GlobalTheory.SecondOrderNbhd.deform_snd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:58:23.718949+00:00
-- url     : https://prove2.me/theorems/5c904e18-552e-4e66-9c95-4768383053cf
-- title:
--   Second Order Nbhd: deform snd
-- statement:
--   The Second Order Nbhd construction uses the deform snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSecondOrderNbhdCommutingDerivations.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSecondOrderNbhdCommutingDerivations.lean#L24-L26

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSecondOrderNbhdCommutingDerivations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TopologicalSpace CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts
open GlobalTheory GlobalTheory.SecondOrderNbhd
open TrivSqZeroExt

theorem GlobalTheory.SecondOrderNbhd.deform_snd {O R : Type} [CommRing O] [Algebra ℂ O] [CommRing R]
    (D : Derivation ℂ O O) (f : O →+* R) (x : O) : (deform D f x).snd = f (D x) := by sorry
