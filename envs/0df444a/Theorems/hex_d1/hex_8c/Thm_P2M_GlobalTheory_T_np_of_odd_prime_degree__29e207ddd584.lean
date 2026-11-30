-- Prove2me | Theorems.hex_d1.hex_8c.Thm_P2M_GlobalTheory_T_np_of_odd_prime_degree__29e207ddd584
-- name    : P2M_GlobalTheory_T_np_of_odd_prime_degree__29e207ddd584
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:12:37.455726+00:00
-- url     : https://prove2.me/theorems/d18c0e64-68d7-43a7-b141-66cb51235a72
-- title:
--   P2 M Global Theory T np of odd prime degree  29e207ddd584: P2 M Global Theory T np of odd prime degree  29e207ddd584
-- statement:
--   The P2 M Global Theory T np of odd prime degree  29e207ddd584 construction uses the P2 M Global Theory T np of odd prime degree  29e207ddd584 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/NpOfOddPrimeDegreeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/NpOfOddPrimeDegreeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NpOfOddPrimeDegree
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_9f.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NpOfOddPrimeDegreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_np_of_odd_prime_degree__29e207ddd584 : ∀ (p : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E], p.Prime → p ≠ 2 → Module.finrank F E = p → NP F E := by sorry

alias «GlobalTheory».«T».«np_of_odd_prime_degree'» := P2M_GlobalTheory_T_np_of_odd_prime_degree__29e207ddd584
