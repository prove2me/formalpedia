-- Prove2me | Theorems.hex_db.hex_3f.Thm_UpperTheory_Gal_G1_pZUnitNorm
-- name    : UpperTheory.Gal.G1.pZUnitNorm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:21:16.743313+00:00
-- url     : https://prove2.me/theorems/db3f4a08-9c1c-56a2-bef4-0f155059e9ea
-- title:
--   G1: p ZUnit Norm
-- statement:
--   The G1 construction uses the p ZUnit Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/PZUnitNorm.lean#L7-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/PZUnitNorm.lean#L7-L45

import Mathlib
import Definitions.hex_7b.hex_bd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PadicUnitNorm
import Definitions.hex_23.hex_32.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PZUnitNorm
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

theorem UpperTheory.Gal.G1.pZUnitNorm :
    PadicUnitNorm → ZUnitNorm := by sorry
