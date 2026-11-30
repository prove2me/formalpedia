-- Prove2me | Theorems.hex_c3.hex_e7.Thm_Formalism_L2_DIV_sd_span_image
-- name    : Formalism.L2.DIV.sd_span_image
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:50:45.066061+00:00
-- url     : https://prove2.me/theorems/c3e75620-cf28-4f06-9b7d-d18883cce25a
-- title:
--   DIV: sd span image
-- statement:
--   The DIV construction uses the sd span image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/StdDual.lean#L184-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/StdDual.lean#L184-L188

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
variable {K : Type} [Field K] [NumberField K]

theorem Formalism.L2.DIV.sd_span_image {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module (𝓞 K) B] (φ : A →ₗ[ℤ] B) (S S' : Set A)
    (h : Submodule.span ℤ S = Submodule.span ℤ S') :
    Submodule.span (𝓞 K) (φ '' S) = Submodule.span (𝓞 K) (φ '' S') := by sorry
