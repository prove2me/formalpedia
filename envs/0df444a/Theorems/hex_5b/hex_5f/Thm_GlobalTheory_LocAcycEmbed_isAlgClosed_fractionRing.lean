-- Prove2me | Theorems.hex_5b.hex_5f.Thm_GlobalTheory_LocAcycEmbed_isAlgClosed_fractionRing
-- name    : GlobalTheory.LocAcycEmbed.isAlgClosed_fractionRing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:08:55.765476+00:00
-- url     : https://prove2.me/theorems/5b5f1f9d-d19e-5fed-99cf-f1431921a80b
-- title:
--   Loc Acyc Embed: is Alg Closed fraction Ring
-- statement:
--   The Loc Acyc Embed construction uses the is Alg Closed fraction Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalLocalBetween.lean#L49-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalLocalBetween.lean#L49-L57

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_aa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRangeOfMonic
import Definitions.hex_79.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalLocalBetween
import Theorems.hex_f5.hex_60.Thm_GlobalTheory_MonicRootRange_isAlgClosed_fractionRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
noncomputable section
open GlobalTheory GlobalTheory.LocAcycEmbed

theorem GlobalTheory.LocAcycEmbed.isAlgClosed_fractionRing (T : Type) [CommRing T] [IsDomain T]
    (hT : GlobalTheory.LocAcyc.AbsIntClosed T) : IsAlgClosed (FractionRing T) := by sorry
