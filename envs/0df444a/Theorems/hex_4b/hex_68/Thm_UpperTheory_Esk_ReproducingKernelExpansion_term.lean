-- Prove2me | Theorems.hex_4b.hex_68.Thm_UpperTheory_Esk_ReproducingKernelExpansion_term
-- name    : UpperTheory.Esk.ReproducingKernelExpansion.term
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:06:36.54187+00:00
-- url     : https://prove2.me/theorems/4b687686-63f0-4cb4-87b0-ebab2ef82b01
-- title:
--   Reproducing Kernel Expansion: term
-- statement:
--   The Reproducing Kernel Expansion construction uses the term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/E5OfReproducingFormula.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/E5OfReproducingFormula.lean#L46-L54

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_bd.hex_14.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_E5OfReproducingFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ReproducingKernelExpansion
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] (D : Dat F I Gf)
variable [Fintype I]

theorem UpperTheory.Esk.ReproducingKernelExpansion.term (k : I → ℕ) (f : X I × Gf → ℂ) (hf : D.IsForm k f) (z : X I) (x : Gf) (γ : PG F) (y : D.Y) :
    D.ee ((D.rep (γ • y).1)⁻¹ * x) * (qq k z (γ • y).2 * f ((γ • y).2, D.rep (γ • y).1)) =
      D.ee ((D.rep y.1)⁻¹ * (D.j γ.out)⁻¹ * x) * (qq k z (D.act γ.out y.2) * D.J k γ.out y.2) * f (y.2, D.rep y.1) := by sorry
