-- Prove2me | Theorems.hex_6b.hex_f2.Thm_GlobalTheory_PosAgree_tU_inv_val
-- name    : GlobalTheory.PosAgree.tU_inv_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T09:23:36.394069+00:00
-- url     : https://prove2.me/theorems/6bf2cde5-c93c-5f1e-8f98-76d59e78aea2
-- title:
--   Pos Agree: t U inv val
-- statement:
--   The Pos Agree construction uses the t U inv val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormalisedSubgroupColumnMatricesEntryZero.lean#L38-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormalisedSubgroupColumnMatricesEntryZero.lean#L38-L38

import Definitions.hex_bd.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCompOfOne
import Definitions.hex_cf.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalisedSubgroupColumnMatricesEntryZero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.RecTie GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.HeightCounting GlobalTheory.CenFrame
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PosAgree
open Matrix
variable {k : Type} [CommRing k] {n : ℕ}

theorem GlobalTheory.PosAgree.tU_inv_val (v φ : Fin n → k) (h : φ ⬝ᵥ v = 0) : (tU v φ h)⁻¹.val = 1 - vecMulVec v φ := by sorry
