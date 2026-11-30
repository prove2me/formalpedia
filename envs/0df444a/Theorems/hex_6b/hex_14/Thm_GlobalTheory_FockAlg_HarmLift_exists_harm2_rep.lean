-- Prove2me | Theorems.hex_6b.hex_14.Thm_GlobalTheory_FockAlg_HarmLift_exists_harm2_rep
-- name    : GlobalTheory.FockAlg.HarmLift.exists_harm2_rep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:36:49.144704+00:00
-- url     : https://prove2.me/theorems/6b14f906-6f57-5ce9-b1a9-888ba00c825d
-- title:
--   Harm Lift: exists harm2 rep
-- statement:
--   The Harm Lift construction uses the exists harm2 rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFockHarmonicRepresentative.lean#L50-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFockHarmonicRepresentative.lean#L50-L60

import Mathlib
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerDecompositionFockNoncompactParts
import Definitions.hex_7b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLineMatrixKroneckerRightFactor
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFockHarmonicRepresentative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.FockAlg MvPolynomial GlobalTheory.FockDeg
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.HarmLift
variable {p q r s : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.FockAlg.HarmLift.exists_harm2_rep : ∀ (P Q R S : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W]
    (pr : Pol P Q R S →ₗ[ℂ] W), (∀ Z : Mat P Q, IsPC Z → ∀ f, pr (fockAct1 P Q R S Z f) = 0) →
    ∀ f, ∃ h ∈ harm2 P Q R S, pr h = pr f := by sorry
