-- Prove2me | Theorems.hex_60.hex_a4.Thm_Formalism_L2_DIV_bc_VV_eq
-- name    : Formalism.L2.DIV.bc_VV_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:11:40.383029+00:00
-- url     : https://prove2.me/theorems/60a4fe7c-3b9f-51e6-b66f-2e47e70c11ee
-- title:
--   DIV: bc VV eq
-- statement:
--   The DIV construction uses the bc VV eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L42-L49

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

theorem Formalism.L2.DIV.bc_VV_eq (K : Type) [Field K] (lam : ι → DomWeight n) :
    VV K lam = Submodule.span K (nbGen fun τ => bideterminantsOfShape K (lam τ).natW) := by sorry
