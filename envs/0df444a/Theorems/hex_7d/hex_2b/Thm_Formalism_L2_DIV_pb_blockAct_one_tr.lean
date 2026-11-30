-- Prove2me | Theorems.hex_7d.hex_2b.Thm_Formalism_L2_DIV_pb_blockAct_one_tr
-- name    : Formalism.L2.DIV.pb_blockAct_one_tr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:19:32.27905+00:00
-- url     : https://prove2.me/theorems/7d2b1563-def8-5623-bdb0-4f3b5ae484cc
-- title:
--   DIV: pb block Act one tr
-- statement:
--   The DIV construction uses the pb block Act one tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefModB.lean#L133-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefModB.lean#L133-L146

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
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
variable {K : Type} [Field K]
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.DIV.pb_blockAct_one_tr (F : Pol K ι n) :
    Formalism.GradedWeylDivisibility.blockAct K (fun _ : ι => (1 : Matrix (Fin n) (Fin n) K)ᵀ) F = F := by sorry
