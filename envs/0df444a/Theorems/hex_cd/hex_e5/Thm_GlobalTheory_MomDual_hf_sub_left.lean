-- Prove2me | Theorems.hex_cd.hex_e5.Thm_GlobalTheory_MomDual_hf_sub_left
-- name    : GlobalTheory.MomDual.hf_sub_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:56:20.489933+00:00
-- url     : https://prove2.me/theorems/cde52342-9f20-447d-9d69-d97ac4f406b1
-- title:
--   Mom Dual: hf sub left
-- statement:
--   The Mom Dual construction uses the hf sub left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsDualBasisOfUnimodularLatticeAtPrime.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsDualBasisOfUnimodularLatticeAtPrime.lean#L18-L20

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

theorem GlobalTheory.MomDual.hf_sub_left (Hm : Matrix (Fin g) (Fin g) ℂ) (z z' w : Fin g → ℂ) :
    hf Hm (z - z') w = hf Hm z w - hf Hm z' w := by sorry
