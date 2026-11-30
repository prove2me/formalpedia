-- Prove2me | Theorems.hex_90.hex_03.Thm_GlobalTheory_PlaceComponents_isIdem_iff
-- name    : GlobalTheory.PlaceComponents.isIdem_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:08:27.295117+00:00
-- url     : https://prove2.me/theorems/90038c62-9563-50aa-af19-d570944ee5d7
-- title:
--   Place Components: is Idem iff
-- statement:
--   The Place Components construction uses the is Idem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsTraceNorm.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsTraceNorm.lean#L74-L76

import Mathlib
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_09.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharacterTrivialNearOne
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.QuadSubfield
open GlobalTheory GlobalTheory.PlaceComponents
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])

theorem GlobalTheory.PlaceComponents.isIdem_iff (m : ℕ) (ε : 𝓞 D.host.K) : IsIdem D lam m ε ↔
    ‖homP D lam (ε : D.host.K) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) ∧ ‖homPbar D lam (ε : D.host.K)‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by sorry
