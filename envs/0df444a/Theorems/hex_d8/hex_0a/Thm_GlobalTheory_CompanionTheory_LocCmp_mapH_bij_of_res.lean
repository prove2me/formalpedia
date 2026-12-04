-- Prove2me | Theorems.hex_d8.hex_0a.Thm_GlobalTheory_CompanionTheory_LocCmp_mapH_bij_of_res
-- name    : GlobalTheory.CompanionTheory.LocCmp.mapH_bij_of_res
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:34:54.000796+00:00
-- url     : https://prove2.me/theorems/d80a2ea0-5200-5bb4-b2b8-6a45271d0bd2
-- title:
--   Loc Cmp: map H bij of res
-- statement:
--   The Loc Cmp construction uses the map H bij of res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapHBijOfRes.lean#L193-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapHBijOfRes.lean#L193-L228

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_c3.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHBijOfRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocCmp
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.LocCmp.mapH_bij_of_res {K L : Cx.{1} R} (φ : Cx.Hom K L (RingHom.id R)) {M M' : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (ε : M →ₗ[R] K.X 0) (ε' : M' →ₗ[R] L.X 0) (a : M →ₗ[R] M')
    (ha : Function.Bijective a) (hc : ∀ x, φ.f 0 (ε x) = ε' (a x)) (hK : K.ResUpTo 1 ε) (hL : L.ResUpTo 1 ε') (n : ℕ) :
    Function.Bijective (φ.mapH n) := by sorry
