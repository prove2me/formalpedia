-- Prove2me | Theorems.hex_4e.hex_6d.Thm_GlobalTheory_CompanionTheory_AvgFree_Ord_line_tot
-- name    : GlobalTheory.CompanionTheory.AvgFree.Ord.line_tot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:59:35.204611+00:00
-- url     : https://prove2.me/theorems/4e6d46de-8aa7-5f43-851a-3c1e82303f95
-- title:
--   Ord: line tot
-- statement:
--   The Ord construction uses the line tot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralOrderDataExistAtPlace.lean#L97-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralOrderDataExistAtPlace.lean#L97-L108

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_71.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralClosureCompletedCMAlgebraCompactOpen
import Definitions.hex_2a.hex_d2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DictionaryStatement
import Definitions.hex_2f.hex_76.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SpectralNormIntegrality_SpecInt
import Definitions.hex_1e.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOrderDataExistAtPlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AvgFree GlobalTheory.CompanionTheory.AvgFree.Ord
open MeasureTheory Filter Topology
open scoped ENNReal NNReal

theorem GlobalTheory.CompanionTheory.AvgFree.Ord.line_tot {k K : Type} [Field k] [CommRing K] [Algebra k K] (A : ValuationSubring k) (O : Subring K)
    (hA : ∀ r ∈ A, algebraMap k K r ∈ O) (φ : K →ₐ[k] k) (e : K)
    (hl : ∀ x, e * x = φ x • e) (x y : K) : ∃ z ∈ O, e * x = z * (e * y) ∨ e * y = z * (e * x) := by sorry
