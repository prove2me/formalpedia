-- Prove2me | Theorems.hex_da.hex_d8.Thm_GlobalTheory_PDivGroup_eq_zero_of_isEt_of_isConn
-- name    : GlobalTheory.PDivGroup.eq_zero_of_isEt_of_isConn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:32:10.910346+00:00
-- url     : https://prove2.me/theorems/dad86a21-8ada-50fb-ac8c-66e6aafc11d1
-- title:
--   PDiv Group: eq zero of is Et of is Conn
-- statement:
--   The PDiv Group construction uses the eq zero of is Et of is Conn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomEqZeroOfIsConnOfIsEt.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomEqZeroOfIsConnOfIsEt.lean#L66-L70

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_29.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowCharEqOfIsReducedFinite
import Definitions.hex_62.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomEqZeroOfIsConnOfIsEt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option autoImplicit false
noncomputable section
open GlobalTheory
open GlobalTheory.PDivGroup
variable {p : ℕ} {k : Type} [Field k]
variable [Fact p.Prime] [CharP k p] [PerfectRing k p]

theorem GlobalTheory.PDivGroup.eq_zero_of_isEt_of_isConn {G H : PDivGroup p k} (hG : G.IsConn) (hH : H.IsEt)
    (f : H ⟶ G) : f = 0 := by sorry
