-- Prove2me | Theorems.hex_66.hex_09.Thm_GlobalTheory_PDA_PDPoly_der_apply
-- name    : GlobalTheory.PDA.PDPoly.der_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:21:05.106158+00:00
-- url     : https://prove2.me/theorems/6609f67c-8e48-5f68-bc2d-a9865dd84ed6
-- title:
--   PDPoly: der apply
-- statement:
--   The PDPoly construction uses the der apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerLinEMulE.lean#L58-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerLinEMulE.lean#L58-L58

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_82.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniqueIsConnOfLift_a61e269281e73a94
import Definitions.hex_30.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerLinEMulE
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
open DividedPowers GlobalTheory.Cris GlobalTheory.CrysConn
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B]

theorem GlobalTheory.PDA.PDPoly.der_apply (Q : PDPoly B) (x : Q.P) : Q.der x = Q.derLin x := by sorry
