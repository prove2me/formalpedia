-- Prove2me | Theorems.hex_d4.hex_50.Thm_GlobalTheory_Ord2_Kill_mem_of_memE
-- name    : GlobalTheory.Ord2.Kill.mem_of_memE
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:23:34.311898+00:00
-- url     : https://prove2.me/theorems/d450e5da-1a1c-5d13-b9b2-9fb5cbd4ccff
-- title:
--   Kill: mem of mem E
-- statement:
--   The Kill construction uses the mem of mem E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CohomologyKernelModPrimePowerKilledByFixedPow.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CohomologyKernelModPrimePowerKilledByFixedPow.lean#L14-L22

import Mathlib
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_9f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsQuotientMapToGSProd
import Definitions.hex_9c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CohomologyKernelModPrimePowerKilledByFixedPow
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
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.Kill
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.Kill.mem_of_memE (c : Coef l) {x : Qbar l} (hE : MemE c x) (hx : ‖x‖ ≤ 1) : x ∈ c.O := by sorry
