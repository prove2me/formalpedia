-- Prove2me | Theorems.hex_58.hex_4c.Thm_GlobalTheory_PDivGroup_prime_smul_id_app
-- name    : GlobalTheory.PDivGroup.prime_smul_id_app
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:07:11.136428+00:00
-- url     : https://prove2.me/theorems/584c0167-d7f8-58f7-bd2a-1511534123b3
-- title:
--   PDiv Group: prime smul id app
-- statement:
--   The PDiv Group construction uses the prime smul id app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L67-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L67-L68

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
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
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

theorem GlobalTheory.PDivGroup.prime_smul_id_app (G : PDivGroup p R) (n : ℕ) (a : G.A n) :
    Hom.app ((p : ℤ_[p]) • 𝟙 G) n a = mulBy R _ p a := by sorry
