-- Prove2me | Theorems.hex_4c.hex_85.Thm_GlobalTheory_RingChain_RingMap_coeff_eq_mk_zeta
-- name    : GlobalTheory.RingChain.RingMap.coeff_eq_mk_zeta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:06:47.201251+00:00
-- url     : https://prove2.me/theorems/4c856917-8edb-5c64-ba83-6ed4735b9842
-- title:
--   Ring Map: coeff eq mk zeta
-- statement:
--   The Ring Map construction uses the coeff eq mk zeta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingChainMap.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingChainMap.lean#L58-L62

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_36.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfThetaPhiInv
import Definitions.hex_73.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingChainMap
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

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
open CategoryTheory WittVector
open scoped TensorProduct Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.RingMap
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
variable {O O' : Type} [CommRing O] [CommRing O'] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)] [Fact ¬IsUnit (p : O')]
variable [IsAdicComplete (Ideal.span {(p : O)}) O] [IsAdicComplete (Ideal.span {(p : O')}) O']

theorem GlobalTheory.RingChain.RingMap.coeff_eq_mk_zeta (ε : PreTilt O p) (n : ℕ) :
    PreTilt.coeff n ε = Ideal.Quotient.mk (Ideal.span {(p : O)}) (zeta ε n) := by sorry
