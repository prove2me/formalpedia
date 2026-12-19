-- Prove2me | Theorems.hex_5c.hex_9c.Thm_GlobalTheory_Ord2_Unbounded_norm_le_one_of_mem
-- name    : GlobalTheory.Ord2.Unbounded.norm_le_one_of_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T14:04:23.186118+00:00
-- url     : https://prove2.me/theorems/5c9c6c5f-c321-5521-a82b-dd7e146ff8ca
-- title:
--   Unbounded: norm le one of mem
-- statement:
--   The Unbounded construction uses the norm le one of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCocycleLocalConditions.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCocycleLocalConditions.lean#L17-L24

import Mathlib
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_49.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CohomologyKernelModPrimePowerKilledByFixedPowStatement
import Definitions.hex_ba.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryInertiaIndependentStatement
import Definitions.hex_c5.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemIntegersOfNormLeOneStatement
import Definitions.hex_d9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfMem
import Definitions.hex_d4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCocycleLocalConditions
import Theorems.hex_6f.hex_05.Thm_GlobalTheory_IntegralElementNorm_norm_le_one_of_mem
import Theorems.hex_d6.hex_c4.Thm_GlobalTheory_Ord2_Rec_norm_le_one_of_mem
import Theorems.hex_e3.hex_a3.Thm_PI_LocalEndW_norm_le_one_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.Unbounded
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.Unbounded.norm_le_one_of_mem (c : Coef l) {x : Qbar l} (hx : x ∈ c.O) : ‖x‖ ≤ 1 := by sorry
