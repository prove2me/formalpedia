-- Prove2me | Theorems.hex_b7.hex_3c.Thm_GlobalTheory_FockGauss_DegLt_sum
-- name    : GlobalTheory.FockGauss.DegLt.sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:54:27.405798+00:00
-- url     : https://prove2.me/theorems/b73c9d56-41d8-578d-920e-f02835c7ea7f
-- title:
--   Deg Lt: sum
-- statement:
--   The Deg Lt construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockExistsUniqueGaussianVector.lean#L122-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockExistsUniqueGaussianVector.lean#L122-L124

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
variable {σ : Type} [DecidableEq σ] (F : Fock σ)
omit [DecidableEq σ]

theorem GlobalTheory.FockGauss.DegLt.sum {k : ℕ} {I : Type} [Fintype I] {f : I → MvPolynomial σ ℂ} (h : ∀ i, DegLt k (f i)) :
    DegLt k (∑ i, f i) := by sorry
