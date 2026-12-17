-- Prove2me | Theorems.hex_9f.hex_05.Thm_UpperTheory_Gal_G1_pAdFour
-- name    : UpperTheory.Gal.G1.pAdFour
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:10:40.252195+00:00
-- url     : https://prove2.me/theorems/9f056a91-72f3-5e8c-8255-7a6ea9f15ac2
-- title:
--   G1: p Ad Four
-- statement:
--   The G1 construction uses the p Ad Four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/PAdFour.lean#L58-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/PAdFour.lean#L58-L99

import Mathlib
import Definitions.hex_7b.hex_bd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PadicUnitNorm
import Definitions.hex_3e.hex_ce.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PAdFour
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

theorem UpperTheory.Gal.G1.pAdFour :
    LocFour → LocUnit → LocRoot → SplitRep → AdFour := by sorry
