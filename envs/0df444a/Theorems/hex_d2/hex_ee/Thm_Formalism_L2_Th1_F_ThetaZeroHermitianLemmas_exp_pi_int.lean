-- Prove2me | Theorems.hex_d2.hex_ee.Thm_Formalism_L2_Th1_F_ThetaZeroHermitianLemmas_exp_pi_int
-- name    : Formalism.L2.Th1.F.ThetaZeroHermitianLemmas.exp_pi_int
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T01:56:56.288357+00:00
-- url     : https://prove2.me/theorems/d2eebf87-08e9-4732-a25a-861271ceca48
-- title:
--   Theta Zero Hermitian Lemmas: exp pi int
-- statement:
--   The Theta Zero Hermitian Lemmas construction uses the exp pi int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/EisensteinTranslationProducts/AnalyticIdentityTheorems/HermHalfRight.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/EisensteinTranslationProducts/AnalyticIdentityTheorems/HermHalfRight.lean#L48-L55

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

theorem Formalism.L2.Th1.F.ThetaZeroHermitianLemmas.exp_pi_int (k : ℤ) :
    Complex.exp (-((Real.pi : ℂ) * Complex.I * (k : ℂ))) = Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ)) := by sorry
