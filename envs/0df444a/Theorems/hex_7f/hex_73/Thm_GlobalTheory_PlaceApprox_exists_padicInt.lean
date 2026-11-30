-- Prove2me | Theorems.hex_7f.hex_73.Thm_GlobalTheory_PlaceApprox_exists_padicInt
-- name    : GlobalTheory.PlaceApprox.exists_padicInt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:15:44.581652+00:00
-- url     : https://prove2.me/theorems/7f73f9d5-d807-55e4-a539-1a7774a8e716
-- title:
--   Place Approx: exists padic Int
-- statement:
--   The Place Approx construction uses the exists padic Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsRatNear.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsRatNear.lean#L53-L57

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRatNear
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.PlaceComponents GlobalTheory.QuadSubfield
open GlobalTheory GlobalTheory.PlaceApprox
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])

theorem GlobalTheory.PlaceApprox.exists_padicInt (h : ∀ m : ℕ, ∃ ε : 𝓞 D.host.K, IsIdem D lam m ε) (c : D.host.K)
    (hc : ‖homP D lam c‖ ≤ 1) : ∃ z : ℤ_[p], zc z = homP D lam c := by sorry
