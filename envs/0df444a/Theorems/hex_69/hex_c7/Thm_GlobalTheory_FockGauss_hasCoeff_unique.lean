-- Prove2me | Theorems.hex_69.hex_c7.Thm_GlobalTheory_FockGauss_hasCoeff_unique
-- name    : GlobalTheory.FockGauss.hasCoeff_unique
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:25:24.419523+00:00
-- url     : https://prove2.me/theorems/69c72fbb-0ac9-5e4d-943c-dd86979adf80
-- title:
--   Fock Gauss: has Coeff unique
-- statement:
--   The Fock Gauss construction uses the has Coeff unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockExistsUniqueGaussianVector.lean#L353-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockExistsUniqueGaussianVector.lean#L353-L361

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

theorem GlobalTheory.FockGauss.hasCoeff_unique {σ : Type} [DecidableEq σ] (F : Fock σ) {v w : F.H} {c : MvPowerSeries σ ℂ}
    (hv : HasCoeff F v c) (hw : HasCoeff F w c) : v = w := by sorry
