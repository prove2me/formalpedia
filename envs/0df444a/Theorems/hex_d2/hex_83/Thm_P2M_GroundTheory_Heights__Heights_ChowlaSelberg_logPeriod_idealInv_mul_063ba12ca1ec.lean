-- Prove2me | Theorems.hex_d2.hex_83.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_logPeriod_idealInv_mul_063ba12ca1ec
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_logPeriod_idealInv_mul_063ba12ca1ec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:10:27.492018+00:00
-- url     : https://prove2.me/theorems/d283521e-f6f2-5129-80f6-ddac417012b8
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg log Period ideal Inv mul 063ba12ca1ec: P2 M Ground Theory Heights  Heights Chowla Selberg log Period ideal Inv mul 063ba12ca1ec
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg log Period ideal Inv mul 063ba12ca1ec construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg log Period ideal Inv mul 063ba12ca1ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PMeanOverEmbeddings.lean#L66-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PMeanOverEmbeddings.lean#L66-L84

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_da.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_StatementsMean
import Definitions.hex_9b.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPeriodLatticeCM
import Definitions.hex_51.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PMeanOverEmbeddings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField NumberField.InfinitePlace GroundTheory.Global GroundTheory.Global.Elliptic Module
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_logPeriod_idealInv_mul_063ba12ca1ec {S : PrimeDiscriminant K} (hArea : IdealInvArea.Statement S)
    (σ : K →+* ℂ) (L : PeriodPair) (hL : latticeEnd L = cmRing σ) (𝔞 : (Ideal (𝓞 K))⁰)
    (hw : discrRatio σ L.lattice (FractionalIdeal.mk0 K 𝔞) ≠ 0) :
    logPeriod (idealLattice σ ↑(FractionalIdeal.mk0 K 𝔞)⁻¹ * L.lattice) =
      logPeriod L.lattice - Real.log (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) +
        (1 / 6) * Real.log ‖discrRatio σ L.lattice (FractionalIdeal.mk0 K 𝔞)‖ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«logPeriod_idealInv_mul» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_logPeriod_idealInv_mul_063ba12ca1ec
