-- Prove2me | Theorems.hex_88.hex_8e.Thm_Formalism_L2_DIV_bc_gen_word
-- name    : Formalism.L2.DIV.bc_gen_word
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:41:56.693209+00:00
-- url     : https://prove2.me/theorems/888e6fd6-8b75-50b5-b05a-437183e76075
-- title:
--   DIV: bc gen word
-- statement:
--   The DIV construction uses the bc gen word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L70-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L70-L87

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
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
variable {K K' : Type} [Field K] [Field K'] (j : K →+* K')
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.DIV.bc_gen_word (lam : ι → DomWeight n) :
    (nbGen fun τ => nbWord K' (lam τ).natW) =
      (fun F : Pol K ι n => MvPolynomial.map j F) '' (nbGen fun τ => nbWord K (lam τ).natW) := by sorry
