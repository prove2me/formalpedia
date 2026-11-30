-- Prove2me | Theorems.hex_60.hex_5c.Thm_GlobalTheory_AbhyankarLocal_locHom_algebraMap
-- name    : GlobalTheory.AbhyankarLocal.locHom_algebraMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:07:25.991872+00:00
-- url     : https://prove2.me/theorems/605ca24b-bfea-523a-a378-f31b8f0296b4
-- title:
--   Abhyankar Local: loc Hom algebra Map
-- statement:
--   The Abhyankar Local construction uses the loc Hom algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocHomAlgebraMap.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocHomAlgebraMap.lean#L29-L32

import Mathlib
import Definitions.hex_29.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocHomAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.AbhyankarLocal
variable (S L D : Type) [CommRing S] [Field L] [Algebra S L] [CommRing D] [Algebra S D]
variable {S L D}

theorem GlobalTheory.AbhyankarLocal.locHom_algebraMap (Q : Ideal (integralClosure D (TensorProduct S D L))) [Q.IsPrime]
    (o : integralClosure S L) :
    locHom Q (algebraMap _ _ o) = algebraMap _ (Localization.AtPrime Q) (toNorm S L D o) := by sorry
