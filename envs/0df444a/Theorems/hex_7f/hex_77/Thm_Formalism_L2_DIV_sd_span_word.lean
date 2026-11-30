-- Prove2me | Theorems.hex_7f.hex_77.Thm_Formalism_L2_DIV_sd_span_word
-- name    : Formalism.L2.DIV.sd_span_word
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:08:46.587942+00:00
-- url     : https://prove2.me/theorems/7f77b73f-3fa7-5aaa-8e22-a3f2c86ad2b8
-- title:
--   DIV: sd span word
-- statement:
--   The DIV construction uses the sd span word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/StdDual.lean#L217-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/StdDual.lean#L217-L224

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
variable (K : Type) [Field K] [NumberField K] {n : ℕ}

theorem Formalism.L2.DIV.sd_span_word (ν : Fin n → ℕ) :
    Submodule.span ℤ (nbWord ℚ ν) = (Formalism.GradedWeylDivisibility.weyl ℤ n n le_rfl ν).map (Formalism.GradedWeylDivisibility.intQ n n) := by sorry
