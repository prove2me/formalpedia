-- Prove2me | Theorems.hex_d0.hex_d2.Thm_GlobalTheory_PDivGroup_relFrob_app_verschiebung_app
-- name    : GlobalTheory.PDivGroup.relFrob_app_verschiebung_app
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:05:44.485844+00:00
-- url     : https://prove2.me/theorems/d0d212a8-85aa-5ea3-9ab4-91e66d91afb0
-- title:
--   PDiv Group: rel Frob app verschiebung app
-- statement:
--   The PDiv Group construction uses the rel Frob app verschiebung app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L102-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L102-L109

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

theorem GlobalTheory.PDivGroup.relFrob_app_verschiebung_app (n : ℕ) (a : G.A n) :
    (relFrob h G).app n ((verschiebung h G).app n a) = mulBy R _ p a := by sorry
