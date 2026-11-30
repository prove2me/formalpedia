-- Prove2me | Theorems.hex_65.hex_3d.Thm_GlobalTheory_FockGauss_inner_X_X
-- name    : GlobalTheory.FockGauss.inner_X_X
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:00:20.285604+00:00
-- url     : https://prove2.me/theorems/653d8894-18d4-4467-ac29-14df24281b0f
-- title:
--   Fock Gauss: inner X X
-- statement:
--   The Fock Gauss construction uses the inner X X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockExistsUniqueGaussianVector.lean#L164-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockExistsUniqueGaussianVector.lean#L164-L171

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

theorem GlobalTheory.FockGauss.inner_X_X (a b : σ) (f g : MvPolynomial σ ℂ) :
    inner ℂ (F.ι (X a * f)) (F.ι (X b * g)) =
      inner ℂ (F.ι (pderiv b f)) (F.ι (pderiv a g)) + if a = b then inner ℂ (F.ι f) (F.ι g) else 0 := by sorry
