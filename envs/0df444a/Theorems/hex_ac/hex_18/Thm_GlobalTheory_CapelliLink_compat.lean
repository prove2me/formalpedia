-- Prove2me | Theorems.hex_ac.hex_18.Thm_GlobalTheory_CapelliLink_compat
-- name    : GlobalTheory.CapelliLink.compat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T09:51:13.222601+00:00
-- url     : https://prove2.me/theorems/ac18133a-fbf3-5592-8060-9a987d32e216
-- title:
--   Capelli Link: compat
-- statement:
--   The Capelli Link construction uses the compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimpleModuleLinkageDualWeylLatticeReduction.lean#L93-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimpleModuleLinkageDualWeylLatticeReduction.lean#L93-L122

import Mathlib
import Definitions.hex_47.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LiftFrameEmbeddingBase
import Definitions.hex_f1.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjectorStatement
import Definitions.hex_6b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalPol
import Definitions.hex_9a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationOperatorFormulaGroupAndProjectorsStatement
import Definitions.hex_ec.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliCoeffDualWeylEqCoeffProdStatement
import Definitions.hex_12.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimpleModuleLinkageDualWeylLatticeReduction
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_5c.hex_2b.Thm_Formalism_FourierDecayAlt_P_Qx6_evalE
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_ba.hex_12.Thm_GlobalTheory_Mem_EtaExt_compat
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_ca.hex_f5.Thm_PI_TermsAtPtFiniteW_HeisW_alg
import Theorems.hex_1b.hex_40.Thm_ReciprocityTheory_AnForm_R_WData_compat
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CapelliLink
open Formalism.CohomologicalDescent.DepthNonnegative GlobalTheory.ExpFrame Formalism.CohomologicalDescent.LD

theorem GlobalTheory.CapelliLink.compat {O : Type} [CommRing O] {N : ℕ} {ι : Type} [DecidableEq ι] {lam mu : ι → ℕ → ℕ} {ϖ : O}
    {Gm : Type} [AddCommGroup Gm] [Module (alg O N lam) Gm]
    (P : ι → (Fin N → ℕ) → Module.End O (NablaT O N lam)) (hP : ∀ σ w, IsProj O N lam σ w (P σ w))
    (Q : ι → (Fin N → ℕ) → Module.End O (NablaT O N mu)) (hQ : ∀ σ w, IsProj O N mu σ w (Q σ w))
    (ψ : Gm →+ (NablaT O N mu ⧸ (Ideal.span {ϖ} • ⊤ : Submodule O (NablaT O N mu))))
    (h2 : ∀ (c : O) z, ψ (algebraMap O (alg O N lam) c • z) = c • ψ z)
    (h3 : ∀ g z y, ψ z = Submodule.Quotient.mk y →
      ψ (grpA O N lam g • z) = Submodule.Quotient.mk (grp O N mu g y))
    (h4 : ∀ τ w (a : alg O N lam) (a' : Module.End O (NablaT O N mu)), IsProj O N lam τ w a →
      IsProj O N mu τ w a' → ∀ z y, ψ z = Submodule.Quotient.mk y → ψ (a • z) = Submodule.Quotient.mk (a' y))
    (Φ : FreeAlgebra O (Letter O N ι)) :
    ∀ z y, ψ z = Submodule.Quotient.mk y →
      ψ (evalA O N lam P hP Φ • z) = Submodule.Quotient.mk (evalE O N mu Q Φ y) := by sorry
