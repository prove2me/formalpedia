-- Prove2me | Theorems.hex_52.hex_13.Thm_GlobalTheory_CompanionTheory_LimV_strip_leaf
-- name    : GlobalTheory.CompanionTheory.LimV.strip_leaf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:43:59.415323+00:00
-- url     : https://prove2.me/theorems/521355ae-61d0-53d1-9536-522a900b35d0
-- title:
--   Lim V: strip leaf
-- statement:
--   The Lim V construction uses the strip leaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LimitVectorIdentity.lean#L126-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LimitVectorIdentity.lean#L126-L142

import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_a4.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRescaledConvergentSubsequenceStatement
import Definitions.hex_39.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalPairTypedStatement
import Definitions.hex_5a.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairSpaceCarriesFlatStatement
import Definitions.hex_94.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAbsoluteCharacterStatement
import Definitions.hex_5b.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoAbsoluteCharacterOneStatement
import Definitions.hex_ca.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CarriesTwistAbsoluteCharacterStatement
import Definitions.hex_a7.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CarriesTwistStatement
import Definitions.hex_83.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStableTwistStatement
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStableInducedSpanStatement
import Definitions.hex_63.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalTypedDiscreteStatement
import Definitions.hex_57.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalTypedExtensionStatement
import Definitions.hex_e1.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalTypedNodeStatement
import Definitions.hex_29.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatNodeFunctionStatement
import Definitions.hex_6c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CarriesInducedNodeStatement
import Definitions.hex_dc.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitVectorIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LimV
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.LimV.strip_leaf {N : ℕ} (V : Submodule ℂ (Sm E N)) (z : ℂ) (u : Tr E N) (h : u.strip = (Tr.leaf V z).strip) :
    ∃ z', u = Tr.leaf V z' := by sorry
