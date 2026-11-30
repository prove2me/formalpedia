-- Prove2me | Theorems.hex_63.hex_7c.Thm_P2M_FubiniStudyChowHeightFormula__Adr_ser_mul_e62248fdee7f
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_ser_mul_e62248fdee7f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:08:14.266135+00:00
-- url     : https://prove2.me/theorems/637c1e97-7140-5dd7-a6c1-385a1f9b12c7
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr ser mul e62248fdee7f: P2 M Fubini Study Chow Height Formula  Adr ser mul e62248fdee7f
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr ser mul e62248fdee7f construction uses the P2 M Fubini Study Chow Height Formula  Adr ser mul e62248fdee7f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/PreOfGens.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/PreOfGens.lean#L33-L35

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_ce.hex_50.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_PreOfGens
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
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
open PowerSeries Finset
variable {B : Type} [CommRing B]

theorem P2M_FubiniStudyChowHeightFormula__Adr_ser_mul_e62248fdee7f (g : ℕ → B) (a b : B) : ser g (a * b) = rescale a (ser g b) := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«ser_mul» := P2M_FubiniStudyChowHeightFormula__Adr_ser_mul_e62248fdee7f
