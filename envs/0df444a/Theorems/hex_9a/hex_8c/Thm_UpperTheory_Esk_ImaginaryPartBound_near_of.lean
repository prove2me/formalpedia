-- Prove2me | Theorems.hex_9a.hex_8c.Thm_UpperTheory_Esk_ImaginaryPartBound_near_of
-- name    : UpperTheory.Esk.ImaginaryPartBound.near_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:12:43.141834+00:00
-- url     : https://prove2.me/theorems/9a8c95f5-e5b0-43f7-b8f1-7390388da883
-- title:
--   Imaginary Part Bound: near of
-- statement:
--   The Imaginary Part Bound construction uses the near of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ImaginaryPartBoundProof.lean#L148-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ImaginaryPartBoundProof.lean#L148-L166

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)

theorem UpperTheory.Esk.ImaginaryPartBound.near_of (hB : B1b) (hC : B1c) (γ1 γ2 : PG F) (z1 z2 : D.Xs) (h1 : γ1 • z1 = z1) (h2 : γ2 • z2 = z2)
    (δ : ℝ) (hδ : 0 ≤ δ) (hk : ∀ v, δ ≤ kap ((z1 : X I) v) ((z2 : X I) v)) :
    Near (δ ^ 2 / 4) z1 ((γ1⁻¹ * γ2) • z1 : D.Xs) := by sorry
