-- Prove2me | Theorems.hex_72.hex_57.Thm_GlobalTheory_MomDual_hf_add_left
-- name    : GlobalTheory.MomDual.hf_add_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:55:59.471116+00:00
-- url     : https://prove2.me/theorems/72572d0a-93fe-5baf-a8bc-a6c175e5b255
-- title:
--   Mom Dual: hf add left
-- statement:
--   The Mom Dual construction uses the hf add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsDualBasisOfUnimodularLatticeAtPrime.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsDualBasisOfUnimodularLatticeAtPrime.lean#L14-L16

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_41.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDualBasisOfUnimodularLatticeAtPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomN Formalism.L2.Ker.JMB
open scoped ComplexConjugate ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.MomDual
variable {g : ℕ}

theorem GlobalTheory.MomDual.hf_add_left (Hm : Matrix (Fin g) (Fin g) ℂ) (z z' w : Fin g → ℂ) :
    hf Hm (z + z') w = hf Hm z w + hf Hm z' w := by sorry
