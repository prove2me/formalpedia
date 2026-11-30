-- Prove2me | Theorems.hex_c6.hex_c4.Thm_Formalism_BasicNotions_Rows_Data_sec_iota
-- name    : Formalism.BasicNotions.Rows.Data.sec_iota
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:51:21.871008+00:00
-- url     : https://prove2.me/theorems/c6c47093-598f-4b14-8ed8-ca626ad41cff
-- title:
--   Data: sec iota
-- statement:
--   The Data construction uses the sec iota property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataBu.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataBu.lean#L22-L28

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.Rows Formalism.BasicNotions.Rows.Data
variable {R : Ranks} (D : Rows.Data R)

theorem Formalism.BasicNotions.Rows.Data.sec_iota (μ : D.Tup) (q : D.Amb μ) (hq : q ∈ D.Qsp μ) : D.sec μ (D.iota μ q) = q := by sorry
