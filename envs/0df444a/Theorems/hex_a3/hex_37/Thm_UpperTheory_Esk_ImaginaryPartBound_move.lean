-- Prove2me | Theorems.hex_a3.hex_37.Thm_UpperTheory_Esk_ImaginaryPartBound_move
-- name    : UpperTheory.Esk.ImaginaryPartBound.move
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:13:06.470012+00:00
-- url     : https://prove2.me/theorems/a33791a2-0a0e-44c7-8b92-be203bcbe84e
-- title:
--   Imaginary Part Bound: move
-- statement:
--   The Imaginary Part Bound construction uses the move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ImaginaryPartBoundProof.lean#L390-L437
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ImaginaryPartBoundProof.lean#L390-L437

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

theorem UpperTheory.Esk.ImaginaryPartBound.move (hE : E0d) (hD : D.Ax) (a : Gf) (c0 : ℝ) (hmink : ∀ z x, ∃ s, s ≠ 0 ∧ c0 ≤ D.Ht s z x)
    (S0 : Finset Gf) (C c : ℝ)
    (hnorm : ∀ z x, c0 ≤ D.Ht ![0, 1] z x → ∃ b : GL (Fin 2) F, b 1 0 = 0 ∧
      (∃ x' ∈ S0, ∃ h ∈ D.H, D.j b * x = x' * h) ∧ Sg C c (D.act b z))
    (Cm : ℝ) (hCm : ∀ s, s ≠ 0 → ∀ x, D.hf s (x * a⁻¹) ≤ Cm * D.hf s x)
    (γ : PG F) (ω : D.Om) (hell : D.TotEll γ.out) (hs : γ • ω = (show D.Om from ((D.rep ω * a : Gf) : Gf ⧸ D.H))) :
    ∃ δ : PG F, δ • ((γ, ω) : D.Cj × D.Om) ∈ Prod.fst '' {q | Good D C c Cm (W D S0) a q} := by sorry
