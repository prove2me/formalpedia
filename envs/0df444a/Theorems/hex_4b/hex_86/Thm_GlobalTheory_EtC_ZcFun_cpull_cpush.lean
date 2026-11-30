-- Prove2me | Theorems.hex_4b.hex_86.Thm_GlobalTheory_EtC_ZcFun_cpull_cpush
-- name    : GlobalTheory.EtC.ZcFun.cpull_cpush
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:52:39.523135+00:00
-- url     : https://prove2.me/theorems/4b86d4ab-46f2-5da7-b4fb-6f28447c19b1
-- title:
--   Zc Fun: cpull cpush
-- statement:
--   The Zc Fun construction uses the cpull cpush property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HypercohomologyPullbackPushforwardFunctorial.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HypercohomologyPullbackPushforwardFunctorial.lean#L22-L26

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_13.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHypercohomologyIsoOfInjectiveResolution
import Definitions.hex_29.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackPushforwardFunctorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ZcFun
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.ZcFun.cpull_cpush {K L I J : Cx R} (f : K ⟶ L) (g : I ⟶ J) (n : ℤ) (x : CohomologyClass L I n) :
    cpull f J n (cpush L g n x) = cpush K g n (cpull f I n x) := by sorry
