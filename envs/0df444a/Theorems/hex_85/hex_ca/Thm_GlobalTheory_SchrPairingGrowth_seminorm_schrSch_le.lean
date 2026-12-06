-- Prove2me | Theorems.hex_85.hex_ca.Thm_GlobalTheory_SchrPairingGrowth_seminorm_schrSch_le
-- name    : GlobalTheory.SchrPairingGrowth.seminorm_schrSch_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:26:46.654067+00:00
-- url     : https://prove2.me/theorems/85cae451-48d2-5852-991d-c43d17491ef2
-- title:
--   Schr Pairing Growth: seminorm schr Sch le
-- statement:
--   The Schr Pairing Growth construction uses the seminorm schr Sch le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerSeminormPolynomialGrowth.lean#L44-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerSeminormPolynomialGrowth.lean#L44-L95

import Mathlib
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRApply
import Definitions.hex_d3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTranslationSeminormBound
import Definitions.hex_31.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSeminormPolynomialGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.SchrPairingGrowth
open GlobalTheory.SchrPairing
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem GlobalTheory.SchrPairingGrowth.seminorm_schrSch_le : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {P : V → V → ℝ} (hP : GlobalTheory.ArchUniq.IsPairing P) (f : 𝓢(V, ℂ)), ∀ k m : ℕ, ∃ (C : ℝ) (N : ℕ), ∀ w : V × V,
    SchwartzMap.seminorm ℂ k m (GlobalTheory.SchrPairing.schrSch hP w f) ≤ C * (1 + ‖w‖) ^ N := by sorry
