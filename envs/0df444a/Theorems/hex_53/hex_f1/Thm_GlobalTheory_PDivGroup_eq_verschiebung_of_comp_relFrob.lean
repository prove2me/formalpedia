-- Prove2me | Theorems.hex_53.hex_f1.Thm_GlobalTheory_PDivGroup_eq_verschiebung_of_comp_relFrob
-- name    : GlobalTheory.PDivGroup.eq_verschiebung_of_comp_relFrob
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:08:38.428156+00:00
-- url     : https://prove2.me/theorems/53f1c105-305a-5c0c-95f4-3be380e1a18b
-- title:
--   PDiv Group: eq verschiebung of comp rel Frob
-- statement:
--   The PDiv Group construction uses the eq verschiebung of comp rel Frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L149-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L149-L152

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
variable (h : (p : R) = 0) (G : PDivGroup p R)
variable {G}

theorem GlobalTheory.PDivGroup.eq_verschiebung_of_comp_relFrob {v : frobTwist h G ⟶ G}
    (e : v ≫ relFrob h G = (p : ℤ_[p]) • 𝟙 _) : v = verschiebung h G := by sorry
