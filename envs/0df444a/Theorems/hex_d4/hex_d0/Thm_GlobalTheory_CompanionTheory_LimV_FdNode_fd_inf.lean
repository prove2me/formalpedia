-- Prove2me | Theorems.hex_d4.hex_d0.Thm_GlobalTheory_CompanionTheory_LimV_FdNode_fd_inf
-- name    : GlobalTheory.CompanionTheory.LimV.FdNode.fd_inf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:29:29.432859+00:00
-- url     : https://prove2.me/theorems/d4d07c75-6f03-5a81-aed9-3cccc3cb1d32
-- title:
--   Fd Node: fd inf
-- statement:
--   The Fd Node construction uses the fd inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimensionalTypedNode.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimensionalTypedNode.lean#L49-L55

import Mathlib
import Definitions.hex_12.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteDeterminingSetStatement
import Definitions.hex_f2.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TypedFirstBlockRestrictionStatement
import Definitions.hex_fb.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TypedSecondBlockRestrictionStatement
import Definitions.hex_eb.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemProdSpanInfStatement
import Definitions.hex_6b.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalProdSpanStatement
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_93.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementA
import Definitions.hex_53.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalTypedNode
import Theorems.hex_d7.hex_ac.Thm_GlobalTheory_GrowthComplete_IsCauchy_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LimV GlobalTheory.CompanionTheory.LimV.FdNode
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N r s : ℕ}

theorem GlobalTheory.CompanionTheory.LimV.FdNode.fd_inf (U : Submodule ℂ (Sm E N)) (K : Subgroup (GL (Fin N) (Af E))) (W : Submodule ℂ (Kinf E N → ℂ))
    (h : FiniteDimensional ℂ (typed U K W)) :
    FiniteDimensional ℂ ↥(U.map (Sm E N).subtype ⊓ typeF K W) := by sorry
