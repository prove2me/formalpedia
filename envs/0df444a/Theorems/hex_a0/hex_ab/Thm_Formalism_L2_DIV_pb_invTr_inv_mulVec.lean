-- Prove2me | Theorems.hex_a0.hex_ab.Thm_Formalism_L2_DIV_pb_invTr_inv_mulVec
-- name    : Formalism.L2.DIV.pb_invTr_inv_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:22:50.612782+00:00
-- url     : https://prove2.me/theorems/a0ab4318-f3c1-5ba0-a20f-45da809fbce7
-- title:
--   DIV: pb inv Tr inv mul Vec
-- statement:
--   The DIV construction uses the pb inv Tr inv mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/PairBDual.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/PairBDual.lean#L41-L46

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_07.hex_55.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairBDual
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
variable {n : ℕ}

theorem Formalism.L2.DIV.pb_invTr_inv_mulVec (B : GL (Fin n) K) (x : Fin n → K) (a : Fin n) :
    ((((inside₂ K n B)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ x) a =
      x ⬝ᵥ fun b => (B : Matrix (Fin n) (Fin n) K) b a := by sorry
