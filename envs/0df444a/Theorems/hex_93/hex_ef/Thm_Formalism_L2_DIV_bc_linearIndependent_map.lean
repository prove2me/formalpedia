-- Prove2me | Theorems.hex_93.hex_ef.Thm_Formalism_L2_DIV_bc_linearIndependent_map
-- name    : Formalism.L2.DIV.bc_linearIndependent_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:41:57.224236+00:00
-- url     : https://prove2.me/theorems/93ef1c7a-900b-5a20-aa79-060537eaa3be
-- title:
--   DIV: bc linear Independent map
-- statement:
--   The DIV construction uses the bc linear Independent map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L452-L468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L452-L468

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

theorem Formalism.L2.DIV.bc_linearIndependent_map {K K' : Type} [Field K] [Field K'] (j : K →+* K') {σ κ : Type}
    (v : κ → MvPolynomial σ K) (hv : LinearIndependent K v) :
    LinearIndependent K' fun i => MvPolynomial.map j (v i) := by sorry
