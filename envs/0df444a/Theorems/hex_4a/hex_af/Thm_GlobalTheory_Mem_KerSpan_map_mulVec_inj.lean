-- Prove2me | Theorems.hex_4a.hex_af.Thm_GlobalTheory_Mem_KerSpan_map_mulVec_inj
-- name    : GlobalTheory.Mem.KerSpan.map_mulVec_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:48:42.848297+00:00
-- url     : https://prove2.me/theorems/4aaf4d80-28a6-59fe-9ede-cb6fbd68dde8
-- title:
--   Ker Span: map mul Vec inj
-- statement:
--   The Ker Span construction uses the map mul Vec inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftThetaMapOrthogonalKernelEqRationalSpan.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftThetaMapOrthogonalKernelEqRationalSpan.lean#L46-L52

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLab
import Definitions.hex_a2.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaMapHilbertModelEqConcreteThetaMapFamilyThreStatement
import Definitions.hex_cd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftLevelFormOrthogonalKilledByThetaMapStatement
import Definitions.hex_4b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftCuspFormSpaceThetaMapEqDataStatement
import Definitions.hex_96.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftMatrixComputesLiftRational
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Definitions.hex_5c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftThetaMapOrthogonalKernelEqRationalSpan
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
open Classical
open GlobalTheory.Mem.R3.HasLabelling
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.KerSpan
variable {K : Type} [Field K] {σ : K →+* ℂ}

theorem GlobalTheory.Mem.KerSpan.map_mulVec_inj {m d : ℕ} (Θ : Matrix (Fin m) (Fin d) K) (hΘ : ∀ a, Θ *ᵥ a = 0 → a = 0)
    (c : Fin d → ℂ) (hc : (Θ.map σ) *ᵥ c = 0) : c = 0 := by sorry
