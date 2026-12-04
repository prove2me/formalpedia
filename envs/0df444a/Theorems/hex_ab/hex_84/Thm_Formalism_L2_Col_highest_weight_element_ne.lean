-- Prove2me | Theorems.hex_ab.hex_84.Thm_Formalism_L2_Col_highest_weight_element_ne
-- name    : Formalism.L2.Col.highest_weight_element_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:22:33.929708+00:00
-- url     : https://prove2.me/theorems/ab8400ae-86f6-5ba2-95b5-7ee3083ca2e3
-- title:
--   Col: highest weight element ne
-- statement:
--   The Col construction uses the highest weight element ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L1817-L1822
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L1817-L1822

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Host Formalism.FrobeniusOrbits
variable (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hLL : cycQ nd2N ≤ LL)

theorem Formalism.L2.Col.highest_weight_element_ne : hwE Examples₂.H0.toHostRaw ndIota LL (exampleField_le_cyclotomic.trans hLL) ≠ 0 := by sorry
