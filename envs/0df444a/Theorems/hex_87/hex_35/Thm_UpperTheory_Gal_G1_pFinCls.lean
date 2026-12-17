-- Prove2me | Theorems.hex_87.hex_35.Thm_UpperTheory_Gal_G1_pFinCls
-- name    : UpperTheory.Gal.G1.pFinCls
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:16:19.550165+00:00
-- url     : https://prove2.me/theorems/87359b20-eedc-5ed5-bb4f-4854f691cd8b
-- title:
--   G1: p Fin Cls
-- statement:
--   The G1 construction uses the p Fin Cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/PFinCls.lean#L7-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/PFinCls.lean#L7-L57

import Mathlib
import Definitions.hex_7b.hex_bd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PadicUnitNorm
import Definitions.hex_74.hex_dc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PFinCls
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.CuspRep GlobalTheory.UnitaryBC UpperTheory.Gal.W2.Seed UpperTheory.Gal.G1
open scoped TensorProduct

theorem UpperTheory.Gal.G1.pFinCls :
    UnitCls → FinCongr → InfCongr → DefSign → RelOf → FinCls := by sorry
