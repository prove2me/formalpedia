-- Prove2me | Theorems.hex_6e.hex_84.Thm_GlobalTheory_CompanionTheory_OrbitCount_cj_eq_self
-- name    : GlobalTheory.CompanionTheory.OrbitCount.cj_eq_self
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:54:28.041496+00:00
-- url     : https://prove2.me/theorems/6e84148e-6588-59b6-bac6-867fc39bb46a
-- title:
--   Orbit Count: cj eq self
-- statement:
--   The Orbit Count construction uses the cj eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiagonalDoubleCosets.lean#L157-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiagonalDoubleCosets.lean#L157-L166

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_f7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbitCount
variable {H : Type} [Group H]

theorem GlobalTheory.CompanionTheory.OrbitCount.cj_eq_self {K : Subgroup H} {t : H} (h1 : ∀ c ∈ K, t * c * t⁻¹ ∈ K)
    (h2 : ∀ c ∈ K, t⁻¹ * c * t ∈ K) : cj K t = K := by sorry
