-- Prove2me | Theorems.hex_86.hex_e9.Thm_P2M_PositivityTheory_RgBcC_kron_conjTranspose__a09e187df1d2
-- name    : P2M_PositivityTheory_RgBcC_kron_conjTranspose__a09e187df1d2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:30:19.970204+00:00
-- url     : https://prove2.me/theorems/86e927c9-683b-5bdd-90f7-2949a47c326a
-- title:
--   P2 M Positivity Theory Rg Bc C kron conj Transpose  a09e187df1d2: P2 M Positivity Theory Rg Bc C kron conj Transpose  a09e187df1d2
-- statement:
--   The P2 M Positivity Theory Rg Bc C kron conj Transpose  a09e187df1d2 construction uses the P2 M Positivity Theory Rg Bc C kron conj Transpose  a09e187df1d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/KronConjTranspose.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/KronConjTranspose.lean#L17-L18

import Mathlib
open Matrix
open scoped Kronecker ComplexConjugate

theorem P2M_PositivityTheory_RgBcC_kron_conjTranspose__a09e187df1d2 {ι₁ ι₂ : Type*} (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by sorry

alias «PositivityTheory».«RgBcC».«kron_conjTranspose'» := P2M_PositivityTheory_RgBcC_kron_conjTranspose__a09e187df1d2
