-- Prove2me | Theorems.hex_74.hex_3f.Thm_GlobalTheory_IntegralAtBothPrimes_isIntegral_of_quadratic
-- name    : GlobalTheory.IntegralAtBothPrimes.isIntegral_of_quadratic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:14:01.500835+00:00
-- url     : https://prove2.me/theorems/743fa42f-1e9d-5e76-92a6-7d33fe105705
-- title:
--   Integral At Both Primes: is Integral of quadratic
-- statement:
--   The Integral At Both Primes construction uses the is Integral of quadratic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsCoprimeMulIntegral.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsCoprimeMulIntegral.lean#L29-L34

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_95.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCoprimeMulIntegral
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

theorem GlobalTheory.IntegralAtBothPrimes.isIntegral_of_quadratic {K : Type*} [CommRing K] (x : K) (a b : ℤ)
    (h : x ^ 2 - (a : K) * x + (b : K) = 0) : IsIntegral ℤ x := by sorry
