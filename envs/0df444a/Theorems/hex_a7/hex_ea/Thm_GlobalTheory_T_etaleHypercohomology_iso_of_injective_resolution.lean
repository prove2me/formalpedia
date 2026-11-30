-- Prove2me | Theorems.hex_a7.hex_ea.Thm_GlobalTheory_T_etaleHypercohomology_iso_of_injective_resolution
-- name    : GlobalTheory.T.etaleHypercohomology_iso_of_injective_resolution
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:56:02.092997+00:00
-- url     : https://prove2.me/theorems/a7ea5e57-a7c1-55d4-b7c6-f433baea70f2
-- title:
--   T: etale Hypercohomology iso of injective resolution
-- statement:
--   The T construction uses the etale Hypercohomology iso of injective resolution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleHypercohomologyIsoOfInjectiveResolutionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleHypercohomologyIsoOfInjectiveResolutionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_13.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHypercohomologyIsoOfInjectiveResolution
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_0c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHypercohomologyIsoOfInjectiveResolutionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etaleHypercohomology_iso_of_injective_resolution : ∀ (R : Type) [CommRing R] (M : Shv R) (C : Cx R) (ε : sgl M ⟶ C), C.IsStrictlyGE 0 → (∀ t, Injective (C.X t)) → QuasiIso ε → ∀ (K : Cx R) (n : ℤ), Nonempty (HK R K M n ≃+ CohomologyClass K C n) := by sorry
