-- Prove2me | Theorems.hex_65.hex_f2.Thm_GlobalTheory_AscFin_MonoJac_eq_idempotent_mul_add_of_mul_sub_eq
-- name    : GlobalTheory.AscFin.MonoJac.eq_idempotent_mul_add_of_mul_sub_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:26:54.254715+00:00
-- url     : https://prove2.me/theorems/65f2c24f-9d86-5676-971c-a1a03fc91c20
-- title:
--   Mono Jac: eq idempotent mul add of mul sub eq
-- statement:
--   The Mono Jac construction uses the eq idempotent mul add of mul sub eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiVertexLatticeSplitsAlongWittAtPlace.lean#L90-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiVertexLatticeSplitsAlongWittAtPlace.lean#L90-L118

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionCoreProjMulCoreEqOne
import Definitions.hex_53.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiVertexLatticeSplitsAlongWittAtPlace
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a0.hex_64.Thm_GlobalTheory_SeeSaw_SplitLat_colMul_rat
import Theorems.hex_eb.hex_63.Thm_GlobalTheory_SeeSaw_SplitLat_colProj_mulVec
import Theorems.hex_ea.hex_f0.Thm_GlobalTheory_SeeSaw_SplitLat_mulVec_eq_sum_colMul
import Theorems.hex_5a.hex_49.Thm_GlobalTheory_SeeSaw_SplitLat_rat_mulVec_mem_latV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.MonoJac
variable {D : D7}
open GlobalTheory.SeeSaw.SplitLat (colProj colProj_mulVec colMul_rat rat_mulVec_mem_latV mulVec_eq_sum_colMul)
open GlobalTheory.SeeSaw.SplitLat (colProj)
variable {A B : HSp D} {c ρ : ℕ}

theorem GlobalTheory.AscFin.MonoJac.eq_idempotent_mul_add_of_mul_sub_eq {n : ℕ} (a : Matrix (Fin n) (Fin c) D.host.E) (hc : c = 2 * ρ) (h : ρ ≤ c) (s : Fin ρ → D.host.E)
    (hs : ∀ p, s p ≠ 0) :
    a = (colsOf a (Fin.castLE h) (fun p : Fin ρ => (-D.host.xi0) ^ (p.1 + 1)) : Matrix (Fin n) (Fin ρ) D.host.E) *
        (cfE c : Matrix (Fin ρ) (Fin c) D.host.E) +
      (colsOf a (fun p : Fin ρ => (Fin.castLE h p : Fin c).rev) s : Matrix (Fin n) (Fin ρ) D.host.E) *
        (cfE' c s : Matrix (Fin ρ) (Fin c) D.host.E) := by sorry
