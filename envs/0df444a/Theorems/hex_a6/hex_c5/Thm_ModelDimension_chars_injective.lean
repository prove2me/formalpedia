-- Prove2me | Theorems.hex_a6.hex_c5.Thm_ModelDimension_chars_injective
-- name    : ModelDimension.chars_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:22:48.827591+00:00
-- url     : https://prove2.me/theorems/a6c54330-141e-4281-b460-a454797dcb90
-- title:
--   Model Dimension: chars injective
-- statement:
--   The Model Dimension construction uses the chars injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EigenLatticeDecomposition.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EigenLatticeDecomposition.lean#L12-L24

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_b2.hex_48.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EigenLatticeDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory.CompanionTheory.Ar
noncomputable section
open ModelDimension
open scoped TensorProduct

theorem ModelDimension.chars_injective {E : Type} [Field E] [NumberField E] {Ω : Type} [Field Ω] {ι : Type} [Fintype ι]
    (emb : ι → (𝓞 E →+* Ω)) (hinj : Function.Injective emb) (hcard : Fintype.card ι = Module.finrank ℚ E)
    (Φ : Ω ⊗[ℤ] 𝓞 E →ₗ[Ω] (ι → Ω)) (hΦ : ∀ a j, Φ (1 ⊗ₜ a) j = emb j a) : Function.Injective Φ := by sorry
