-- Prove2me | Theorems.hex_aa.hex_9d.Thm_GlobalTheory_IntegralAtBothPrimes_exists_coprime_mul_integral
-- name    : GlobalTheory.IntegralAtBothPrimes.exists_coprime_mul_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:19:18.379537+00:00
-- url     : https://prove2.me/theorems/aa9d8296-f461-46e3-ac29-76c7205b3912
-- title:
--   Integral At Both Primes: exists coprime mul integral
-- statement:
--   The Integral At Both Primes construction uses the exists coprime mul integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsCoprimeMulIntegral.lean#L36-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsCoprimeMulIntegral.lean#L36-L62

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_95.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCoprimeMulIntegral
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.QuadSubfield GlobalTheory.PlaceComponents
open GlobalTheory GlobalTheory.IntegralAtBothPrimes

theorem GlobalTheory.IntegralAtBothPrimes.exists_coprime_mul_integral (D : D7) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (c : D.host.K)
    (h1 : ‖atP D lam c‖ ≤ 1) (h2 : ‖atPbar D lam c‖ ≤ 1) :
    ∃ s : ℕ, Nat.Coprime s p ∧ ∃ z : 𝓞 D.host.K, (s : D.host.K) * c = (z : D.host.K) := by sorry
