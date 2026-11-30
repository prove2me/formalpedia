-- Prove2me | Theorems.hex_98.hex_32.Thm_GlobalTheory_EtaleAway_isEtaleAt_of_formallyEtale_baseChange
-- name    : GlobalTheory.EtaleAway.isEtaleAt_of_formallyEtale_baseChange
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:54:38.903809+00:00
-- url     : https://prove2.me/theorems/98324743-966e-4b33-a975-145abcf9f77e
-- title:
--   Etale Away: is Etale At of formally Etale base Change
-- statement:
--   The Etale Away construction uses the is Etale At of formally Etale base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormallyEtaleAwayOfEtaleOffMaximalIdeal.lean#L7-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormallyEtaleAwayOfEtaleOffMaximalIdeal.lean#L7-L36

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_b2.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyEtaleAwayOfEtaleOffMaximalIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.EtaleAway

theorem GlobalTheory.EtaleAway.isEtaleAt_of_formallyEtale_baseChange (S B : Type) [CommRing S] [CommRing B] [Algebra S B]
    (Q : Ideal B) [Q.IsPrime]
    (h : Algebra.FormallyEtale (Localization.AtPrime (Q.under S))
      (TensorProduct S (Localization.AtPrime (Q.under S)) B)) :
    Algebra.FormallyEtale S (Localization.AtPrime Q) := by sorry
