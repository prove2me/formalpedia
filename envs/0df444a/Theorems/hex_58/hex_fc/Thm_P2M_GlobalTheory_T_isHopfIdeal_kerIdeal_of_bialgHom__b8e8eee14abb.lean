-- Prove2me | Theorems.hex_58.hex_fc.Thm_P2M_GlobalTheory_T_isHopfIdeal_kerIdeal_of_bialgHom__b8e8eee14abb
-- name    : P2M_GlobalTheory_T_isHopfIdeal_kerIdeal_of_bialgHom__b8e8eee14abb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:39.012977+00:00
-- url     : https://prove2.me/theorems/58fc1d7f-ec26-5c03-aaff-2bffa121808c
-- title:
--   P2 M Global Theory T is Hopf Ideal ker Ideal of bialg Hom  b8e8eee14abb: P2 M Global Theory T is Hopf Ideal ker Ideal of bialg Hom  b8e8eee14abb
-- statement:
--   The P2 M Global Theory T is Hopf Ideal ker Ideal of bialg Hom  b8e8eee14abb construction uses the P2 M Global Theory T is Hopf Ideal ker Ideal of bialg Hom  b8e8eee14abb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHopfIdealKerIdealOfBialgHomStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHopfIdealKerIdealOfBialgHomStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ae.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHopfIdealKerIdealOfBialgHom
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_26.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHopfIdealKerIdealOfBialgHomStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isHopfIdeal_kerIdeal_of_bialgHom__b8e8eee14abb : ∀ (k A B : Type) [CommRing k] [CommRing A] [CommRing B] [HopfAlgebra k A] [HopfAlgebra k B] (f : B →ₐc[k] A), (kerIdeal f).IsHopfIdeal k := by sorry

alias «GlobalTheory».«T».«isHopfIdeal_kerIdeal_of_bialgHom'» := P2M_GlobalTheory_T_isHopfIdeal_kerIdeal_of_bialgHom__b8e8eee14abb
