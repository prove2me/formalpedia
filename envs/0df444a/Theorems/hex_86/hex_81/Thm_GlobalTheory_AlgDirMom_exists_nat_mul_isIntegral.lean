-- Prove2me | Theorems.hex_86.hex_81.Thm_GlobalTheory_AlgDirMom_exists_nat_mul_isIntegral
-- name    : GlobalTheory.AlgDirMom.exists_nat_mul_isIntegral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:13:31.514132+00:00
-- url     : https://prove2.me/theorems/8681b415-d371-552b-b4fb-dd01b03f7775
-- title:
--   Alg Dir Mom: exists nat mul is Integral
-- statement:
--   The Alg Dir Mom construction uses the exists nat mul is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AlgebraicDirectionScaledEmbedding.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AlgebraicDirectionScaledEmbedding.lean#L12-L23

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_ba.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostRank
import Definitions.hex_59.hex_71.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicDirectionScaledEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.AlgDirMom

theorem GlobalTheory.AlgDirMom.exists_nat_mul_isIntegral {E : Type} [Field E] [NumberField E] (c : E) :
    ∃ m : ℕ, 0 < m ∧ IsIntegral ℤ ((m : E) * c) := by sorry
