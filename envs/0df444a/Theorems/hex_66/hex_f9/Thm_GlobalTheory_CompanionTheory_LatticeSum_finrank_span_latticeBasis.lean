-- Prove2me | Theorems.hex_66.hex_f9.Thm_GlobalTheory_CompanionTheory_LatticeSum_finrank_span_latticeBasis
-- name    : GlobalTheory.CompanionTheory.LatticeSum.finrank_span_latticeBasis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:02:41.590795+00:00
-- url     : https://prove2.me/theorems/66f9c8a9-2112-553f-af0e-22b460721ef9
-- title:
--   Lattice Sum: finrank span lattice Basis
-- statement:
--   The Lattice Sum construction uses the finrank span lattice Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableInverseQuarticOverLattice.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableInverseQuarticOverLattice.lean#L34-L38

import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_2e.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableInverseQuarticOverLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatticeSum
open NumberField.mixedEmbedding
open scoped Classical

theorem GlobalTheory.CompanionTheory.LatticeSum.finrank_span_latticeBasis (K : Type) [Field K] [NumberField K] :
    Module.finrank ℤ (Submodule.span ℤ (Set.range (latticeBasis K))) = Module.finrank ℚ K := by sorry
