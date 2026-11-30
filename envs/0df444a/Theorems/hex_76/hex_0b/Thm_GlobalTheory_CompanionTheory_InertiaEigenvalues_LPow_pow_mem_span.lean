-- Prove2me | Theorems.hex_76.hex_0b.Thm_GlobalTheory_CompanionTheory_InertiaEigenvalues_LPow_pow_mem_span
-- name    : GlobalTheory.CompanionTheory.InertiaEigenvalues.LPow.pow_mem_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:22:09.709029+00:00
-- url     : https://prove2.me/theorems/760bf049-8679-451c-af6d-62a8a24f9881
-- title:
--   LPow: pow mem span
-- statement:
--   The LPow construction uses the pow mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AinfInvPiModXiPowBoundedDenominator.lean#L48-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AinfInvPiModXiPowBoundedDenominator.lean#L48-L81

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_59.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfInvPiModXiPowBoundedDenominator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertiaEigenvalues GlobalTheory.CompanionTheory.InertiaEigenvalues.LPow

theorem GlobalTheory.CompanionTheory.InertiaEigenvalues.LPow.pow_mem_span {R : Type*} [CommRing R] (y ξ c v : R) (a k n M : ℕ)
    (hξ : ξ = y ^ a + c * (1 + y * v)) (hM : 1 ≤ M) (hk : k ≤ a * n) :
    c ^ (n + M - 1) ∈ Ideal.span {y ^ k, ξ ^ M} := by sorry
