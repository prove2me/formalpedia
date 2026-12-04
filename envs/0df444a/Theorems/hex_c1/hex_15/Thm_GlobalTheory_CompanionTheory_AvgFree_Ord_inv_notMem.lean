-- Prove2me | Theorems.hex_c1.hex_15.Thm_GlobalTheory_CompanionTheory_AvgFree_Ord_inv_notMem
-- name    : GlobalTheory.CompanionTheory.AvgFree.Ord.inv_notMem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:59:40.738664+00:00
-- url     : https://prove2.me/theorems/c115f214-97eb-541d-a8a7-daf120ddeeb1
-- title:
--   Ord: inv not Mem
-- statement:
--   The Ord construction uses the inv not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralOrderDataExistAtPlace.lean#L133-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralOrderDataExistAtPlace.lean#L133-L145

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_71.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralClosureCompletedCMAlgebraCompactOpen
import Definitions.hex_2a.hex_d2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DictionaryStatement
import Definitions.hex_2f.hex_76.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SpectralNormIntegrality_SpecInt
import Definitions.hex_1e.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOrderDataExistAtPlace
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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

theorem GlobalTheory.CompanionTheory.AvgFree.Ord.inv_notMem {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    [FirstCountableTopology K] (O : Subring K) (hc : IsCompact (O : Set K)) (t : Kˣ) (e : K) (he : e ≠ 0)
    (ht : Tendsto (fun j : ℕ => e * (t : K) ^ j) atTop (𝓝 0)) : ((t⁻¹ : Kˣ) : K) ∉ O := by sorry
