-- Prove2me | Theorems.hex_cf.hex_30.Thm_GlobalTheory_ThK_SplitInv_rt_sub
-- name    : GlobalTheory.ThK.SplitInv.rt_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:06:44.523361+00:00
-- url     : https://prove2.me/theorems/cf30113e-fdd4-50d1-a82b-9f5ee0993c9e
-- title:
--   Split Inv: rt sub
-- statement:
--   The Split Inv construction uses the rt sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdmissibleCompletelyReducible.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdmissibleCompletelyReducible.lean#L10-L10

import Mathlib
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_53.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdmissibleCompletelyReducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ThK.SplitInv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SplitInv

theorem GlobalTheory.ThK.SplitInv.rt_sub {H : Type} [Group H] (k : H) (φ ψ : H → ℂ) : rt k (φ - ψ) = rt k φ - rt k ψ := by sorry
