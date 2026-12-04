-- Prove2me | Theorems.hex_b9.hex_8a.Thm_GlobalTheory_FockHeisQuad_term_eq
-- name    : GlobalTheory.FockHeisQuad.term_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:49:07.953982+00:00
-- url     : https://prove2.me/theorems/b98aae4e-a6c4-558f-9a6e-cb7efcbe397e
-- title:
--   Fock Heis Quad: term eq
-- statement:
--   The Fock Heis Quad construction uses the term eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockAct2EqSymmetrisedHeisenbergQuadratic.lean#L92-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockAct2EqSymmetrisedHeisenbergQuadratic.lean#L92-L132

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_1c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirFockAct1SubCasimirFockAct2
import Definitions.hex_b5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAct2EqSymmetrisedHeisenbergQuadratic
import Theorems.hex_79.hex_64.Thm_Formalism_FN_WDiv_term_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open MeasureTheory Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealWeil
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.FockHeisQuad
variable {P Q R S : ℕ}

theorem GlobalTheory.FockHeisQuad.term_eq (Y : Mat R S) (hY : Y ∈ upq R S) (a : Ix P Q) (b : Ix R S) :
    (4 * Real.pi * Complex.I : ℂ)⁻¹ • ((lineSign a b / 4) •
      ((heisOp (Matrix.single a b (1 : ℂ) * Yᵀ) * heisOp (Matrix.single a b Complex.I) +
          heisOp (Matrix.single a b Complex.I) * heisOp (Matrix.single a b (1 : ℂ) * Yᵀ)) -
        (heisOp (Matrix.single a b Complex.I * Yᵀ) * heisOp (Matrix.single a b (1 : ℂ)) +
          heisOp (Matrix.single a b (1 : ℂ)) * heisOp (Matrix.single a b Complex.I * Yᵀ)))) =
    ∑ b' : Ix R S, ((1 / 4 : ℂ) * Y b' b) • (raiB (a, b') * lowB (a, b) + lowB (a, b) * raiB (a, b')) +
      ∑ b' : Ix R S, ((1 / 4 : ℂ) * Y b b') • (lowB (a, b') * raiB (a, b) + raiB (a, b) * lowB (a, b')) := by sorry
