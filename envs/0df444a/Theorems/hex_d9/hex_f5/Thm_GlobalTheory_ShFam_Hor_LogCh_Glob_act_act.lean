-- Prove2me | Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ShFam_Hor_LogCh_Glob_act_act
-- name    : GlobalTheory.ShFam.Hor.LogCh.Glob.act_act
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:35:13.10664+00:00
-- url     : https://prove2.me/theorems/d9f5cf2e-ee55-5c06-84a0-dc2d4d6a8508
-- title:
--   Glob: act act
-- statement:
--   The Glob construction uses the act act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGlobalHolomorphicLatticeBasisConvex.lean#L104-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGlobalHolomorphicLatticeBasisConvex.lean#L104-L107

import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_3c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGlobalHolomorphicLatticeBasisConvex
import Theorems.hex_6a.hex_55.Thm_GlobalTheory_PrincipalDatum_act_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_1f.hex_ce.Thm_GlobalTheory_ThetaReal_act_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Topology
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh GlobalTheory.ShFam.Hor.LogCh.Glob
variable {g r : ℕ}

theorem GlobalTheory.ShFam.Hor.LogCh.Glob.act_act (m n : Matrix (Fin r) (Fin r) ℤ) (l : Fin r → Fin g → ℂ) : act m (act n l) = act (m * n) l := by sorry
