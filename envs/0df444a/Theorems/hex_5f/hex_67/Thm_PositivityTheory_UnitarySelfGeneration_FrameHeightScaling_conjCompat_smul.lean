-- Prove2me | Theorems.hex_5f.hex_67.Thm_PositivityTheory_UnitarySelfGeneration_FrameHeightScaling_conjCompat_smul
-- name    : PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.conjCompat_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:01:24.668475+00:00
-- url     : https://prove2.me/theorems/5f67b5c1-4f53-5458-bdbb-b28552ade08c
-- title:
--   Frame Height Scaling: conj Compat smul
-- statement:
--   The Frame Height Scaling construction uses the conj Compat smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuSelfA.lean#L73-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuSelfA.lean#L73-L75

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_83.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSphereMeanEqOfFrameNormEq
import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField MeasureTheory GlobalTheory.ChowHt GlobalTheory.HeightUnique ReciprocityTheory.MultiplicativeHeights
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.FrameHeightScaling

theorem PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.conjCompat_smul {F : Type} [Field F] {N : ℕ} {A : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ σ, (A σ).det ≠ 0) (h : ConjCompat A) {c : ℂ} (hc : c ≠ 0) : ConjCompat fun σ => c • A σ := by sorry
