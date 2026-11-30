-- Prove2me | Theorems.hex_8f.hex_29.Thm_P2M_GlobalTheory_CompanionTheory_Ar_HT_om__between_of_testPoints_f78e0fa498ec
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_HT_om__between_of_testPoints_f78e0fa498ec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:31:00.476188+00:00
-- url     : https://prove2.me/theorems/8f29e9d3-b273-5182-98a7-42bae4389041
-- title:
--   P2 M Global Theory Companion Theory Ar HT om  between of test Points f78e0fa498ec: P2 M Global Theory Companion Theory Ar HT om  between of test Points f78e0fa498ec
-- statement:
--   The P2 M Global Theory Companion Theory Ar HT om  between of test Points f78e0fa498ec construction uses the P2 M Global Theory Companion Theory Ar HT om  between of test Points f78e0fa498ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HodgeTateChartTestPoint.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HodgeTateChartTestPoint.lean#L9-L10

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_ed.hex_ec.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcChart
import Definitions.hex_6a.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateChartTestPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT

theorem P2M_GlobalTheory_CompanionTheory_Ar_HT_om__between_of_testPoints_f78e0fa498ec : ∀ (A K : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K] [CharZero K] (E : Type) [Field E] [NumberField E] (c : E ≃+* E) (hc : ∀ x, c (c x) = x) (p R N : ℕ) [Fact p.Prime] (Ω : Type) [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω] (D : HTChart A K c p R N Ω) (κ : A), κ ∣ (p : A) ^ R → Module.Projective A D.om' → D.HasTestPoints κ → D.om' ≤ D.om ∧ (∀ x ∈ D.om, κ • x ∈ D.om') := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«HT».«om'_between_of_testPoints» := P2M_GlobalTheory_CompanionTheory_Ar_HT_om__between_of_testPoints_f78e0fa498ec
