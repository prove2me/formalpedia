-- Prove2me | Theorems.hex_c6.hex_47.Thm_GlobalTheory_FockGauss_gaussPoly_mul
-- name    : GlobalTheory.FockGauss.gaussPoly_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:54:27.959054+00:00
-- url     : https://prove2.me/theorems/c6472562-45f7-5707-8b67-0c67a6a68d26
-- title:
--   Fock Gauss: gauss Poly mul
-- statement:
--   The Fock Gauss construction uses the gauss Poly mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockExistsUniqueGaussianVector.lean#L281-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockExistsUniqueGaussianVector.lean#L281-L283

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_14.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockExistsUniqueGaussianVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc Matrix MvPolynomial Filter Topology
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.FockGauss
variable {P Q : ℕ} (F : Fock (Ix P Q)) (A : Matrix (Fin P) (Fin Q) ℂ)
variable (x : Ix P Q → ℂ)

theorem GlobalTheory.FockGauss.gaussPoly_mul (f : MvPolynomial (Ix P Q) ℂ) :
    gaussPoly A x * f = quadMul A f + ∑ l, x l • (X l * f) := by sorry
