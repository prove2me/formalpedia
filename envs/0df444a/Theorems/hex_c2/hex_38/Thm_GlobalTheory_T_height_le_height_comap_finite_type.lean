-- Prove2me | Theorems.hex_c2.hex_38.Thm_GlobalTheory_T_height_le_height_comap_finite_type
-- name    : GlobalTheory.T.height_le_height_comap_finite_type
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:25:54.317355+00:00
-- url     : https://prove2.me/theorems/c238d0c7-11fd-5847-a67a-5aae2ab494e8
-- title:
--   T: height le height comap finite type
-- statement:
--   The T construction uses the height le height comap finite type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightLeHeightComapFiniteTypeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightLeHeightComapFiniteTypeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ec.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeHeightComapFiniteType
import Mathlib
import Definitions.hex_c6.hex_e7.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_AlgStep
import Definitions.hex_dd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeHeightComapFiniteTypeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.height_le_height_comap_finite_type : ∀ (R S : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S] [Algebra.FiniteType R S] [Algebra.IsAlgebraic R S] (q : Ideal S) [q.IsPrime], q.height ≤ (q.comap (algebraMap R S)).height := by sorry
