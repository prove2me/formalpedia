-- Prove2me | Theorems.hex_c1.hex_85.Thm_Formalism_L2_DIV_sd_span_wordK
-- name    : Formalism.L2.DIV.sd_span_wordK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:08:41.189136+00:00
-- url     : https://prove2.me/theorems/c1850a9b-f6c7-530c-8aec-d91e27730186
-- title:
--   DIV: sd span word K
-- statement:
--   The DIV construction uses the sd span word K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/StdDual.lean#L251-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/StdDual.lean#L251-L256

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

theorem Formalism.L2.DIV.sd_span_wordK (hE : Formalism.GradedWeylDivisibility.WeylEqDualNabla) (ν : Fin n → ℕ) (hν : Antitone ν) :
    Submodule.span (𝓞 K) (nbWord K ν) = Submodule.span (𝓞 K) (Set.range (sdDeltaK K ν)) := by sorry
