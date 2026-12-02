-- Prove2me | Theorems.hex_99.hex_5a.Thm_Formalism_L2_DIV_nabDelBaseChangeAt_of
-- name    : Formalism.L2.DIV.nabDelBaseChangeAt_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:00:08.408122+00:00
-- url     : https://prove2.me/theorems/995a4d8e-27dc-57c2-b988-011593bd8b99
-- title:
--   DIV: nab Del Base Change At of
-- statement:
--   The DIV construction uses the nab Del Base Change At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L709-L721
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L709-L721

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

theorem Formalism.L2.DIV.nabDelBaseChangeAt_of (hbc : NabDelBaseChange) (hle : NabLeVV) (htl : TauLatLattice) (hdl : DualFrLattice)
    (hdf : BaseChangeDualFr) : NabDelBaseChangeAt := by sorry
