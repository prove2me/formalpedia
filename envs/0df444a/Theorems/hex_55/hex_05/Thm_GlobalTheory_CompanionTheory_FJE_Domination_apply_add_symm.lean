-- Prove2me | Theorems.hex_55.hex_05.Thm_GlobalTheory_CompanionTheory_FJE_Domination_apply_add_symm
-- name    : GlobalTheory.CompanionTheory.FJE.Domination.apply_add_symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:41:08.533712+00:00
-- url     : https://prove2.me/theorems/55058f89-a9c2-5746-a994-dd0db03d277f
-- title:
--   Domination: apply add symm
-- statement:
--   The Domination construction uses the apply add symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FourierJacobiTermsSummable.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FourierJacobiTermsSummable.lean#L60-L64

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_54.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftEisensteinLevelSubgroup
import Definitions.hex_d7.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumMeas
import Definitions.hex_05.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShAdd
import Definitions.hex_bc.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentreCharacterProperties
import Definitions.hex_ea.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeTranslationPreservedStatement
import Definitions.hex_bb.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientHeisenbergEquivarianceStatement
import Definitions.hex_c7.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierJacobiTermsSummable
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FJE GlobalTheory.CompanionTheory.FJE.Domination
variable {D : D7} {n ρ p : ℕ} {hn : ρ + p = n}

theorem GlobalTheory.CompanionTheory.FJE.Domination.apply_add_symm {A : Type*} [TopologicalSpace A] [AddCommGroup A] (T : (A × A) ≃ₜ+ (A × A)) {a₁ a₂ b₁ b₂ y : A}
    (h : T (a₁, a₂) = (b₁, b₂)) : T (a₁ + (T.symm (y, 0)).1, a₂ + (T.symm (y, 0)).2) = (b₁ + y, b₂) := by sorry
