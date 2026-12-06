-- Prove2me | Theorems.hex_63.hex_8c.Thm_GlobalTheory_Mem_R3_IsotMult_finrank_isot_killed_eq
-- name    : GlobalTheory.Mem.R3.IsotMult.finrank_isot_killed_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:06:23.036948+00:00
-- url     : https://prove2.me/theorems/638c9b27-1b74-5878-9bbd-e9dd7c7f4f2f
-- title:
--   Isot Mult: finrank isot killed eq
-- statement:
--   The Isot Mult construction uses the finrank isot killed eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankBaseRowsIsotypicEqGoodFormsIsotypic.lean#L30-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankBaseRowsIsotypicEqGoodFormsIsotypic.lean#L30-L65

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_13.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignAtBasePlaceEqEmbedding
import Definitions.hex_c0.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockFrameConjugationIdentity
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreClausesOfWeakCharacterisation
import Definitions.hex_9c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKilledEqOfEqualMultiplicitiesStatement
import Definitions.hex_dc.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateModelsMultiplicityEqual
import Definitions.hex_73.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotypicSumInfGroupAlgebraKilledEqBotStatement
import Definitions.hex_2a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyIsoOfEquivariantHomIntoIsotypicSumStatement
import Definitions.hex_c9.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RankEquivariantHomsIntoIsotypicSumOfIsoStatement
import Definitions.hex_be.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteTypeIsotypicPartEqISupEquivariantHomsFrameStatement
import Definitions.hex_80.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotypicSumEqOfFramesInnerConjStatement
import Definitions.hex_2d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleFiniteTypeFrameOfCuspMapStatement
import Definitions.hex_02.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RankIsotypicConjTypeEqConjModelStatement
import Definitions.hex_86.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankBaseRowsIsotypicEqGoodFormsIsotypic
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.CuspMult
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.IsotMult

theorem GlobalTheory.Mem.R3.IsotMult.finrank_isot_killed_eq : ∀ (H : Type) [Group H] [TopologicalSpace H] (S0 X Y : Type) [AddCommGroup S0] [Module ℂ S0] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] (σ0 : Representation ℂ H S0) (ρ : Representation ℂ H X) (ρ' : Representation ℂ H Y) (C : Submodule ℂ X) (C' : Submodule ℂ Y) (I : Set (MonoidAlgebra ℂ H)), σ0.IsIrreducible → (killed σ0 I ≠ ⊥ → (homInto σ0 ρ C ≠ ⊥ ∨ homInto σ0 ρ' C' ≠ ⊥) → GlobalTheory.PRep.IsAdmissible σ0) → (killed σ0 I ≠ ⊥ → GlobalTheory.PRep.IsAdmissible σ0 → Module.rank ℂ (homInto σ0 ρ C) = Module.rank ℂ (homInto σ0 ρ' C')) → (∀ x ∈ killed ρ I, IsOpen {g : H | ρ g x = x}) → (∀ y ∈ killed ρ' I, IsOpen {g : H | ρ' g y = y}) → FiniteDimensional ℂ ((⨆ f ∈ homInto σ0 ρ C, LinearMap.range f) ⊓ killed ρ I : Submodule ℂ X) → FiniteDimensional ℂ ((⨆ f ∈ homInto σ0 ρ' C', LinearMap.range f) ⊓ killed ρ' I : Submodule ℂ Y) → Module.finrank ℂ ((⨆ f ∈ homInto σ0 ρ C, LinearMap.range f) ⊓ killed ρ I : Submodule ℂ X) = Module.finrank ℂ ((⨆ f ∈ homInto σ0 ρ' C', LinearMap.range f) ⊓ killed ρ' I : Submodule ℂ Y) := by sorry
