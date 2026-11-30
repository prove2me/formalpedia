-- Prove2me | Theorems.hex_67.hex_9b.Thm_GlobalTheory_CommutatorCharacter_continuous_toZModPow
-- name    : GlobalTheory.CommutatorCharacter.continuous_toZModPow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:55:56.036051+00:00
-- url     : https://prove2.me/theorems/679bc6ef-5052-5dee-b999-ce90ad9440bd
-- title:
--   Commutator Character: continuous to ZMod Pow
-- statement:
--   The Commutator Character construction uses the continuous to ZMod Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsContinuousCharacter.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsContinuousCharacter.lean#L35-L43

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_64.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsContinuousCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership
open GlobalTheory GlobalTheory.CommutatorCharacter
variable {D : D7} {N N' : ℕ}

theorem GlobalTheory.CommutatorCharacter.continuous_toZModPow {p : ℕ} [Fact p.Prime] (n : ℕ) {X : Type*} [TopologicalSpace X]
    (f : ZMod (p ^ n) → X) : Continuous fun a : ℤ_[p] => f (PadicInt.toZModPow n a) := by sorry
