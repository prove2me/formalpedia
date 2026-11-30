-- Prove2me | Theorems.hex_4d.hex_c4.Thm_GlobalTheory_FockGauss_re_sum_inner_nonneg
-- name    : GlobalTheory.FockGauss.re_sum_inner_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:27:18.604166+00:00
-- url     : https://prove2.me/theorems/4dc4cae2-0122-5c09-85d3-03374ee65928
-- title:
--   Fock Gauss: re sum inner nonneg
-- statement:
--   The Fock Gauss construction uses the re sum inner nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockExistsUniqueGaussianVector.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockExistsUniqueGaussianVector.lean#L16-L31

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
open scoped MatrixOrder

theorem GlobalTheory.FockGauss.re_sum_inner_nonneg {n H : Type} [Fintype n] [DecidableEq n] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (u : n → H) :
    0 ≤ (∑ k, ∑ l, M k l * inner ℂ (u k) (u l)).re := by sorry
