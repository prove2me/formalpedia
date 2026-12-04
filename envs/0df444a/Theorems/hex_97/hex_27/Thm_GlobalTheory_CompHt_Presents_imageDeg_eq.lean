-- Prove2me | Theorems.hex_97.hex_27.Thm_GlobalTheory_CompHt_Presents_imageDeg_eq
-- name    : GlobalTheory.CompHt.Presents.imageDeg_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:27:38.245488+00:00
-- url     : https://prove2.me/theorems/97278f5a-28b4-5d10-a41f-dddba301e567
-- title:
--   Presents: image Deg eq
-- statement:
--   The Presents construction uses the image Deg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AevalEqZeroOfMemConeIdeal.lean#L271-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AevalEqZeroOfMemConeIdeal.lean#L271-L274

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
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
open GlobalTheory GlobalTheory.CompHt
open MvPolynomial NumberField Module Filter Topology GlobalTheory.ChowHt
open scoped ENNReal
variable {K V Ω : Type} [Field K] [AddCommGroup V] [Module K V] [Field Ω] [Algebra K Ω]
variable [NumberField K] [Module (𝓞 K) V]
variable {Nm : (K →+* ℂ) → V → ℝ} {L : Submodule (𝓞 K) V} {ev : V →ₗ[K] Ω} {D : ℕ}

theorem GlobalTheory.CompHt.Presents.imageDeg_eq {T : Adelic.HermSys K} (hT : Presents T Nm L ev) {δ : ℕ}
    {f : MvPolynomial (Fin (D + 1) × Fin T.N) K} (hf : IsChowFormInt T.imageIdeal D δ f) : imageDeg ev D = δ := by sorry
