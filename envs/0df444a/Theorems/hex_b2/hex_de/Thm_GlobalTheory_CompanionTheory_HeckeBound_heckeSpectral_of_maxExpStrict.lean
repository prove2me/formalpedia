-- Prove2me | Theorems.hex_b2.hex_de.Thm_GlobalTheory_CompanionTheory_HeckeBound_heckeSpectral_of_maxExpStrict
-- name    : GlobalTheory.CompanionTheory.HeckeBound.heckeSpectral_of_maxExpStrict
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:39:17.029869+00:00
-- url     : https://prove2.me/theorems/b2de108a-3ad4-5671-a7f2-e337c3a8841b
-- title:
--   Hecke Bound: hecke Spectral of max Exp Strict
-- statement:
--   The Hecke Bound construction uses the hecke Spectral of max Exp Strict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeSpectralOfStrictExponent.lean#L25-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeSpectralOfStrictExponent.lean#L25-L76

import Mathlib
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_98.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorJacquetEigenLeftStatement
import Definitions.hex_62.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorJacquetEigenRightStatement
import Definitions.hex_c6.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetQuotientEigenvectorStatement
import Definitions.hex_3f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerPowTendstoZeroStatement
import Definitions.hex_96.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeSpectralOfStrictExponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeBound

theorem GlobalTheory.CompanionTheory.HeckeBound.heckeSpectral_of_maxExpStrict (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) (hs : IsSmooth π) (hi : π.IsIrreducible)
    (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (hF : GlobalTheory.Published.StandardFunctorsFiniteLength)
    (hM : Zls.MaxExpStrict π) : Zls.HeckeSpectral π := by sorry
