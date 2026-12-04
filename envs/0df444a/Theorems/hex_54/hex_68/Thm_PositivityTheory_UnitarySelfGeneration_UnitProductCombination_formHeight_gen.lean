-- Prove2me | Theorems.hex_54.hex_68.Thm_PositivityTheory_UnitarySelfGeneration_UnitProductCombination_formHeight_gen
-- name    : PositivityTheory.UnitarySelfGeneration.UnitProductCombination.formHeight_gen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:17:24.767779+00:00
-- url     : https://prove2.me/theorems/5468c442-70f4-5171-b8ab-cca849f76c77
-- title:
--   Unit Product Combination: form Height gen
-- statement:
--   The Unit Product Combination construction uses the form Height gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/FormHeightGen.lean#L144-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/FormHeightGen.lean#L144-L159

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
open MvPolynomial NumberField GlobalTheory.ChowHt GlobalTheory.CompHt

theorem PositivityTheory.UnitarySelfGeneration.UnitProductCombination.formHeight_gen {K : Type} [Field K] [NumberField K] {B N m δ : ℕ} (hN : 0 < N)
    (g : Matrix (Fin N) (Fin m) K) (hg : Submodule.span K (Set.range g.col) = ⊤)
    (A : (K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) (hA : ∀ σ, (A σ).det ≠ 0)
    (Mt : (K →+* ℂ) → Matrix (Fin m) (Fin m) ℂ)
    (hMt : ∀ (σ : K →+* ℂ) (x : Fin N → ℂ), ∑ a, ‖∑ k, Mt σ k a * ∑ j, σ (g j k) * x j‖ ^ 2 =
      GlobalTheory.Adelic.archSize (A σ) x ^ 2)
    {Φ : MvPolynomial (Fin B × Fin N) K} (h0 : Φ ≠ 0) (hΦ : ReciprocityTheory.MultiplicativeHeights.IsMultiHomogeneous (fun _ => δ) Φ) :
    formHeight δ (1 : Matrix (Fin m) (Fin m) K) Mt (linSubst g Φ) = formHeight δ g A Φ := by sorry
