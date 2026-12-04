-- Prove2me | Theorems.hex_9c.hex_2e.Thm_GlobalTheory_TypeSum_CasBasis_Expand_decomp
-- name    : GlobalTheory.TypeSum.CasBasis.Expand.decomp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:11:45.822157+00:00
-- url     : https://prove2.me/theorems/9c2e3aaa-27a5-5a5b-9a95-8e935f9aa66f
-- title:
--   Expand: decomp
-- statement:
--   The Expand construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SignatureLieSetExpandOrthonormalBases.lean#L98-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SignatureLieSetExpandOrthonormalBases.lean#L98-L113

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_55.hex_38.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthonormalBasesMemUnitaryLieAlgebra
import Definitions.hex_d4.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SignatureLieSetExpandOrthonormalBases
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.TypeSum.CasBasis.Expand
variable {n : ℕ}
variable {ε : Fin n → Bool}

theorem GlobalTheory.TypeSum.CasBasis.Expand.decomp (U : Mx n) :
    U = ∑ a, U a a • unitE a a + ∑ a, ∑ b, if a < b then pairTerm U (a, b) else 0 := by sorry
