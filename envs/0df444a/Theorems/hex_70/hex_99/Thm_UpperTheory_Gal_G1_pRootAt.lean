-- Prove2me | Theorems.hex_70.hex_99.Thm_UpperTheory_Gal_G1_pRootAt
-- name    : UpperTheory.Gal.G1.pRootAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:22:40.211164+00:00
-- url     : https://prove2.me/theorems/70998d54-d47a-5b9f-9262-67310283eb89
-- title:
--   G1: p Root At
-- statement:
--   The G1 construction uses the p Root At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/PRootAt.lean#L6-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/PRootAt.lean#L6-L24

import Mathlib
import Definitions.hex_c0.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_AuxiliaryInertOddPrime
import Definitions.hex_7c.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PRootAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.CuspRep GlobalTheory.UnitaryBC UpperTheory.Gal.W2.Seed UpperTheory.Gal.G1 UpperTheory.Gal.Int.Geo GlobalTheory.CongL
open scoped TensorProduct

theorem UpperTheory.Gal.G1.pRootAt :
    RootAt := by sorry
