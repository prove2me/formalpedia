-- Prove2me | Theorems.hex_82.hex_6b.Thm_Formalism_L2_KerInert_not_square_of_jacobi_neg_one
-- name    : Formalism.L2.KerInert.not_square_of_jacobi_neg_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T03:06:53.885945+00:00
-- url     : https://prove2.me/theorems/826b7e28-a8a3-5df9-8e45-1846b7e81ec8
-- title:
--   Ker Inert: not square of jacobi neg one
-- statement:
--   The Ker Inert construction uses the not square of jacobi neg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/NotSquareOfJacobiNegOne.lean#L51-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/NotSquareOfJacobiNegOne.lean#L51-L62

import Definitions.hex_a8.hex_5a.Def_Formalism_LocalToGlobal_InertKernelTheory_OneCopyTh1S
import Definitions.hex_e4.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ReBase
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_44.hex_fb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_RenameBlockSingleVariableSeries
import Definitions.hex_72.hex_22.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OneLetterGaussTranslateOfCmCase
import Definitions.hex_02.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_LatticeOnly
import Definitions.hex_19.hex_b1.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_IntegralSeriesOneLetter
import Definitions.hex_8f.hex_86.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_NotSquareOfJacobiNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical

theorem Formalism.L2.KerInert.not_square_of_jacobi_neg_one (p : ℕ) [Fact p.Prime] (d : ℕ) (hj : jacobiSym (-(d : ℤ)) p = -1) :
    ¬ ∃ a : ZMod p, a ^ 2 = -(d : ZMod p) := by sorry
