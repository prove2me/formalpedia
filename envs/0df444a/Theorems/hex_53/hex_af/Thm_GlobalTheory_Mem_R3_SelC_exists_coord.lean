-- Prove2me | Theorems.hex_53.hex_af.Thm_GlobalTheory_Mem_R3_SelC_exists_coord
-- name    : GlobalTheory.Mem.R3.SelC.exists_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:56:15.461586+00:00
-- url     : https://prove2.me/theorems/53af35ff-60c6-5460-b01e-5037d1af0f2b
-- title:
--   Sel C: exists coord
-- statement:
--   The Sel C construction uses the exists coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSelfDualLatticeNormOneIdealRankOne.lean#L59-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSelfDualLatticeNormOneIdealRankOne.lean#L59-L87

import Mathlib
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColRecCEvBijective
import Definitions.hex_38.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NuRowSuccEqWt
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
import Definitions.hex_c8.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubDetSubStdL
import Definitions.hex_42.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90USurjective
import Definitions.hex_46.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSelfDualLatticeNormOneIdealRankOne
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d1.hex_98.Thm_Formalism_L2_Th1_F_PeriodAreaSignLemmas_exists_coord
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_e1.hex_d8.Thm_GlobalTheory_OrthoProdTheta_exists_coord
import Theorems.hex_85.hex_1d.Thm_GlobalTheory_Proof_LatticeNormalFormUnipotent_exists_coord
import Theorems.hex_be.hex_bc.Thm_GlobalTheory_SelfDualGenus_exists_coord
import Theorems.hex_4f.hex_72.Thm_PI_EtaInfGenW_single
import Theorems.hex_be.hex_a5.Thm_ReciprocityTheory_ChartRestriction_L3_StandardSymmetricSums_exists_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.L2.Indef GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.R3
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.SelC

theorem GlobalTheory.Mem.R3.SelC.exists_coord {K W : Type} [Field K] [AddCommGroup W] [Module ℂ W] (σ : K →+* ℂ) {n d : ℕ}
    (Ψ : (Fin n → K) ≃ₗ[K] (Fin d → K)) (j : (Fin n → K) →ₛₗ[σ] W)
    (li : LinearIndependent ℂ fun i => j (Pi.single i 1)) (sp : Submodule.span ℂ (Set.range fun i => j (Pi.single i 1)) = ⊤) :
    ∃ ι : W ≃ₗ[ℂ] (Fin d → ℂ), ∀ y, ι (j y) = fun a => σ (Ψ y a) := by sorry
