-- Prove2me | Theorems.hex_c0.hex_8b.Thm_PositivityTheory_UnitarySelfGeneration_UnitProductCombination_XB_mean_gen
-- name    : PositivityTheory.UnitarySelfGeneration.UnitProductCombination.XB.mean_gen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:16:21.629417+00:00
-- url     : https://prove2.me/theorems/c08b762c-285e-5227-a5fa-bd7d52b376d3
-- title:
--   XB: mean gen
-- statement:
--   The XB construction uses the mean gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/FormHeightGen.lean#L108-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/FormHeightGen.lean#L108-L136

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_4d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsImageHeightUnique
import Definitions.hex_17.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMultiHomogeneousRenameCastLE
import Definitions.hex_6d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianFirstCoordsMeasurePreserving
import Definitions.hex_6f.hex_2a.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_FormHeightGen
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
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.UnitProductCombination PositivityTheory.UnitarySelfGeneration.UnitProductCombination.XB
open MeasureTheory Set MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory.SphereMeanDrop GlobalTheory.ChowHt

theorem PositivityTheory.UnitarySelfGeneration.UnitProductCombination.XB.mean_gen {B N m δ : ℕ} (hN : 0 < N) (G : Matrix (Fin N) (Fin m) ℂ) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.det ≠ 0) (M : Matrix (Fin m) (Fin m) ℂ)
    (h : ∀ x : Fin N → ℂ, ∑ a, ‖∑ k, M k a * ∑ j, G j k * x j‖ ^ 2 = GlobalTheory.Adelic.archSize A x ^ 2)
    {f : MvPolynomial (Fin B × Fin N) ℂ} (hf : f ≠ 0) (hm : IsMultiHomogeneous (fun _ => δ) f) :
    blockSphereMean B m (linSubst M (linSubst G f)) + (B : ℝ) * δ * (harmonic (m - 1) : ℝ) / 2 =
      blockSphereMean B N (linSubst A f) + (B : ℝ) * δ * (harmonic (N - 1) : ℝ) / 2 := by sorry
