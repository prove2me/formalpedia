-- Prove2me | Theorems.hex_59.hex_a1.Thm_Formalism_L2_DIV_sd_betaQ_spec
-- name    : Formalism.L2.DIV.sd_betaQ_spec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T08:37:43.268929+00:00
-- url     : https://prove2.me/theorems/59a1de80-4d06-4d7e-8164-c6bf17150972
-- title:
--   DIV: sd beta Q spec
-- statement:
--   The DIV construction uses the sd beta Q spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/StdDual.lean#L28-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/StdDual.lean#L28-L37

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c4.hex_0d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaRoundFreeHolds
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {n : ℕ} (ν : Fin n → ℕ)

theorem Formalism.L2.DIV.sd_betaQ_spec : LinearIndependent ℚ (sdBetaQ ν) ∧
    Submodule.span ℚ (Set.range (sdBetaQ ν)) = Formalism.GradedWeylDivisibility.dualWeyl ℚ n n ν := by sorry
