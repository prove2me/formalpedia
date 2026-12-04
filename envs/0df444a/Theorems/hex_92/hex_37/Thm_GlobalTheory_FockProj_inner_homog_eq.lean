-- Prove2me | Theorems.hex_92.hex_37.Thm_GlobalTheory_FockProj_inner_homog_eq
-- name    : GlobalTheory.FockProj.inner_homog_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:48:15.982752+00:00
-- url     : https://prove2.me/theorems/9237225c-fdbd-5f17-aa23-a2e0b3422d76
-- title:
--   Fock Proj: inner homog eq
-- statement:
--   The Fock Proj construction uses the inner homog eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockInvariantSubspaceEquivariantProjection.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockInvariantSubspaceEquivariantProjection.lean#L16-L31

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerDecompositionFockNoncompactParts
import Definitions.hex_b9.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAdjoints
import Definitions.hex_01.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAdjointOrthogonalInjective
import Definitions.hex_b2.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockInvariantSubspaceEquivariantProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.FockProj
variable {σ : Type} [DecidableEq σ] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : MvPolynomial σ ℂ →ₗ[ℂ] H}

theorem GlobalTheory.FockProj.inner_homog_eq (hι : IsFockIP ι) {n : ℕ} {h : MvPolynomial σ ℂ} (hh : h.IsHomogeneous n)
    (g : MvPolynomial σ ℂ) :
    inner ℂ (ι h) (ι g) = inner ℂ (ι h) (ι (homogeneousComponent n g)) := by sorry
