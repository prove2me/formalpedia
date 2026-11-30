-- Prove2me | Theorems.hex_cc.hex_91.Thm_GlobalTheory_CompanionTheory_InertiaEigenvalues_LPow_l_pow_mem
-- name    : GlobalTheory.CompanionTheory.InertiaEigenvalues.LPow.l_pow_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T20:36:54.308812+00:00
-- url     : https://prove2.me/theorems/cc912bc0-6dc0-55eb-9649-675202e2cc8d
-- title:
--   LPow: l pow mem
-- statement:
--   The LPow construction uses the l pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AinfInvPiModXiPowBoundedDenominator.lean#L83-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AinfInvPiModXiPowBoundedDenominator.lean#L83-L90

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

theorem GlobalTheory.CompanionTheory.InertiaEigenvalues.LPow.l_pow_mem (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (k n M : ℕ)
    (hM : 1 ≤ M) (hk : k ≤ (l - 1) * n) :
    ((l : ℕ) : Ainf l) ^ (n + M - 1) ∈ Ideal.span {AI.π₁ ^ k, AI.ξ ^ M} := by sorry
