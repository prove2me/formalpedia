-- Prove2me | Theorems.hex_58.hex_b9.Thm_Formalism_L2_Th1_F_ThetaZeroHermitianLemmas_herm_sub_swap
-- name    : Formalism.L2.Th1.F.ThetaZeroHermitianLemmas.herm_sub_swap
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T01:50:06.986606+00:00
-- url     : https://prove2.me/theorems/58b90f51-9ec3-49cf-9c84-2b5ee5e70739
-- title:
--   Theta Zero Hermitian Lemmas: herm sub swap
-- statement:
--   The Theta Zero Hermitian Lemmas construction uses the herm sub swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/EisensteinTranslationProducts/AnalyticIdentityTheorems/HermHalfRight.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/EisensteinTranslationProducts/AnalyticIdentityTheorems/HermHalfRight.lean#L31-L35

import Definitions.hex_c5.hex_d8.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_ThetaZeroLogDerivative
import Definitions.hex_9e.hex_c7.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_HermHalfRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
open Formalism.L2.Th1.F.ThetaZeroHermitianLemmas

theorem Formalism.L2.Th1.F.ThetaZeroHermitianLemmas.herm_sub_swap (L : PeriodPair) (x y : ℂ) :
    herm L x y - herm L y x = -(2 * Complex.I * (altE L y x : ℂ)) := by sorry
