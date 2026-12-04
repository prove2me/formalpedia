-- Prove2me | Theorems.hex_8c.hex_1a.Thm_Formalism_IndefR_CxPass_BlockMetrics_metOf_smul
-- name    : Formalism.IndefR.CxPass.BlockMetrics.metOf_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:41:25.198839+00:00
-- url     : https://prove2.me/theorems/8c1a51e8-c3f3-51d5-851f-45ecf751b4cc
-- title:
--   Block Metrics: met Of smul
-- statement:
--   The Block Metrics construction uses the met Of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L150-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L150-L158

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.BlockMetrics
open Formalism.L2.DIV

theorem Formalism.IndefR.CxPass.BlockMetrics.metOf_smul {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (hc : 0 < c) :
    metOf ((c : ℂ) • Y) = (((c ^ 2)⁻¹ : ℝ) : ℂ) • metOf Y := by sorry
