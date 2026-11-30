-- Prove2me | Theorems.hex_d6.hex_e5.Thm_GlobalTheory_PurityDisc_discr_ne_zero_of_etale
-- name    : GlobalTheory.PurityDisc.discr_ne_zero_of_etale
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:01:38.347682+00:00
-- url     : https://prove2.me/theorems/d6e51f06-9778-4cfb-8aea-689d23be746e
-- title:
--   Purity Disc: discr ne zero of etale
-- statement:
--   The Purity Disc construction uses the discr ne zero of etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleOfEtaleAtHeightOnePrimes.lean#L41-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleOfEtaleAtHeightOnePrimes.lean#L41-L63

import Mathlib
import Definitions.hex_fe.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfEtaleAtHeightOnePrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PurityDisc
open TensorProduct

theorem GlobalTheory.PurityDisc.discr_ne_zero_of_etale (K A : Type) [Field K] [CommRing A] [Algebra K A] {ι : Type}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K A) [Algebra.Etale K A] :
    Algebra.discr K b ≠ 0 := by sorry
