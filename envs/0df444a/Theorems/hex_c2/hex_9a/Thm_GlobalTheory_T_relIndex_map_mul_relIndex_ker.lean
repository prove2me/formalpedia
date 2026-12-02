-- Prove2me | Theorems.hex_c2.hex_9a.Thm_GlobalTheory_T_relIndex_map_mul_relIndex_ker
-- name    : GlobalTheory.T.relIndex_map_mul_relIndex_ker
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:33:43.824819+00:00
-- url     : https://prove2.me/theorems/c29a4aa0-5dc9-544c-9c75-742a2875721e
-- title:
--   T: rel Index map mul rel Index ker
-- statement:
--   The T construction uses the rel Index map mul rel Index ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexMapMulRelIndexKerStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexMapMulRelIndexKerStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexMapMulRelIndexKer
import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_6d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexMapMulRelIndexKerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.relIndex_map_mul_relIndex_ker : ∀ {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (A B : Submodule R M), A ≤ B → A.toAddSubgroup.relIndex B.toAddSubgroup = (A.map f).toAddSubgroup.relIndex (B.map f).toAddSubgroup * (A ⊓ LinearMap.ker f).toAddSubgroup.relIndex (B ⊓ LinearMap.ker f).toAddSubgroup := by sorry
