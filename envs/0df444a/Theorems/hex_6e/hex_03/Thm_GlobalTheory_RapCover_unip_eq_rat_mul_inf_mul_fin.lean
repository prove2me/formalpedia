-- Prove2me | Theorems.hex_6e.hex_03.Thm_GlobalTheory_RapCover_unip_eq_rat_mul_inf_mul_fin
-- name    : GlobalTheory.RapCover.unip_eq_rat_mul_inf_mul_fin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T03:23:37.483156+00:00
-- url     : https://prove2.me/theorems/6e03d9b8-0a38-5fa5-880f-5785dbe476f6
-- title:
--   Rap Cover: unip eq rat mul inf mul fin
-- statement:
--   The Rap Cover construction uses the unip eq rat mul inf mul fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalAdelicEqRatMulBoundedRealMulLeve.lean#L12-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalAdelicEqRatMulBoundedRealMulLeve.lean#L12-L40

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_c0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartUnipotentFderivContinuousOn
import Definitions.hex_0f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalSubBoundedInfiniteSmallFiniteStatement
import Definitions.hex_47.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalAdelicEqRatMulBoundedRealMulLeve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
noncomputable section
open GlobalTheory GlobalTheory.RapCover

theorem GlobalTheory.RapCover.unip_eq_rat_mul_inf_mul_fin : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (s : ℕ)
    (L : Set (GL (Fin a) (Af E))), L ∈ nhds (1 : GL (Fin a) (Af E)) → ∃ R : ℝ, 0 ≤ R ∧ ∀ x : BlockIx a s → Ad E,
    ∃ (ξ : BlockIx a s → E) (z : BlockIx a s → Cinf E) (k : GL (Fin a) (Af E)), k ∈ L ∧ ‖z‖ ≤ R ∧
    unip x = ratGL E a (unip ξ) * infGL E a (unip z) * finGL E a k := by sorry
