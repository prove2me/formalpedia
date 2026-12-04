-- Prove2me | Theorems.hex_a5.hex_fb.Thm_GlobalTheory_CompanionTheory_LocVan_Frame_eigenframe
-- name    : GlobalTheory.CompanionTheory.LocVan.Frame.eigenframe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:02:59.274279+00:00
-- url     : https://prove2.me/theorems/a5fb7432-51fe-55d3-96ac-d376ffa2f946
-- title:
--   Frame: eigenframe
-- statement:
--   The Frame construction uses the eigenframe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBasisDiagonalTwistedCentralizer.lean#L208-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBasisDiagonalTwistedCentralizer.lean#L208-L263

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_64.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBasisDiagonalTwistedCentralizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan GlobalTheory.CompanionTheory.LocVan.Frame
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LocVan.Frame.eigenframe (n : ℕ) (d : GL (Fin n) ℂ) (W₁ W₂ : Submodule ℂ (Fin n → ℂ))
    (hs : (d * thC n d).val.charpoly.Separable) (hle : W₁ ≤ W₂)
    (h1 : perpD (starRingEnd ℂ) d W₁ = W₂) (h2 : perpD (starRingEnd ℂ) d W₂ = W₁) :
    ∃ P : GL (Fin n) ℂ,
      (∀ t ∈ twCent (thC n) d, ∃ a : Fin n → ℂ, (P⁻¹ * t * P).val = Matrix.diagonal a) ∧
      (∀ X ∈ nilrad W₁ W₂, ∀ i, ((P⁻¹ : GL (Fin n) ℂ).val * X * P.val) i i = 0) ∧
      (∀ t ∈ twCent (thC n) d, img t W₁ = W₁ ∧ img t W₂ = W₂) := by sorry
