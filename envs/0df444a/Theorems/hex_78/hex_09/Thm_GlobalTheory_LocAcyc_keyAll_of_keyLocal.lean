-- Prove2me | Theorems.hex_78.hex_09.Thm_GlobalTheory_LocAcyc_keyAll_of_keyLocal
-- name    : GlobalTheory.LocAcyc.keyAll_of_keyLocal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:44:17.416204+00:00
-- url     : https://prove2.me/theorems/7809e67d-8f06-5d31-a07e-1158826751f2
-- title:
--   Loc Acyc: key All of key Local
-- statement:
--   The Loc Acyc construction uses the key All of key Local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsorTrivialGenericFibreOfStrictHenselClosedFib.lean#L106-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsorTrivialGenericFibreOfStrictHenselClosedFib.lean#L106-L199

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_8c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsIntClosedLocalizationAndQuotient
import Definitions.hex_55.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorTrivialGenericFibreOfStrictHenselClosedFib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.LocAcyc
open CategoryTheory

theorem GlobalTheory.LocAcyc.keyAll_of_keyLocal : KeyLocal → KeyAll := by sorry
